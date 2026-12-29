"""Compiler for prog, a Python-syntax accumulator language.

Globals start at zero. Declare arrays with array(size), aliases with
alias(array, offset). Byte input starts at text[0]. A procedure takes no
arguments and uses globals. jump(name) is a tail transfer, halt() stops.
String constants denote the checksum of a task name.
"""
import ast
from collections import Counter, defaultdict
from pathlib import Path
import isa

class Compiler:
    def __init__(self):
        self.items = []
        self.labels = {}
        self.calls = defaultdict(list)
        self.arrays = {'text':1}
        self.variables = {}
        self.free = 7001
        self.serial = 0
        self.part = 'entry'

    def alloc(self,n):
        addr = self.free
        self.free += n
        return addr

    def var(self,k):
        if k not in self.variables:
            self.variables[k] = self.alloc(1)
        return self.variables[k]

    def fresh(self):
        self.serial += 1
        return self.serial

    def mark(self,label):
        assert label not in self.labels
        self.labels[label] = len(self.items)

    def emit(self,op,k=0,idx=False):
        self.items.append((isa.Ins(op,k,idx),self.part))

    def literal(self,e):
        if isinstance(e,ast.Constant):
            v = e.value
            return sum(map(ord,v)) if isinstance(v,str) else int(v)
        if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.USub):
            v = self.literal(e.operand)
            if v is not None: return -v

    def addr(self,e,d):
        if isinstance(e,ast.Name): return self.var(e.id),False
        base = self.arrays[e.value.id]
        i = e.slice
        while isinstance(i,ast.BinOp) and self.literal(i.right) is not None:
            base += self.literal(i.right)*(-1 if isinstance(i.op,ast.Sub) else 1)
            i = i.left
        c = self.literal(i)
        if c is not None: return base+c,False
        self.expr(i,d)
        self.emit('TAX')
        return base,True

    def expr(self,e,d=0):
        c = self.literal(e)
        if c is not None: self.emit('LDI',c)
        elif isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.USub):
            self.binary(ast.Constant(0),e.operand,True,d)
        elif isinstance(e,ast.BinOp):
            assert isinstance(e.op,(ast.Add,ast.Sub))
            self.binary(e.left,e.right,isinstance(e.op,ast.Sub),d)
        else: self.emit('LDA',*self.addr(e,d))

    def binary(self,l,r,sub,d=0):
        op = 'SUB' if sub else 'ADD'
        c = self.literal(r)
        if c is not None:
            self.expr(l,d)
            if c: self.emit('ADI',-c if sub else c)
        elif isinstance(r,ast.Name):
            self.expr(l,d)
            self.emit(op,self.var(r.id))
        elif isinstance(r,ast.Subscript) and (isinstance(l,ast.Name) or self.literal(l) is not None):
            addr = self.addr(r,d)
            self.expr(l,d)
            self.emit(op,*addr)
        elif not sub and (isinstance(l,ast.Name) or self.literal(l) is not None):
            self.binary(r,l,False,d)
        else:
            self.expr(r,d)
            t = self.var(('tmp',d))
            self.emit('STA',t)
            self.expr(l,d+1)
            self.emit(op,t)

    def branch(self,e,label,when):
        if isinstance(e,ast.BoolOp):
            direct = isinstance(e.op,ast.Or)==when
            end = self.fresh()
            for v in e.values[:-1]:
                self.branch(v,label if direct else end,when if direct else not when)
            self.branch(e.values[-1],label,when)
            self.mark(end)
            return
        if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.Not):
            return self.branch(e.operand,label,not when)
        op = 'JZ'
        if isinstance(e,ast.Compare):
            assert len(e.ops)==1
            cmp = e.ops[0]
            l,r = e.left,e.comparators[0]
            if isinstance(cmp,(ast.Eq,ast.NotEq)):
                if isinstance(cmp,ast.NotEq): when = not when
            else:
                op = 'JN'
                if isinstance(cmp,(ast.Gt,ast.LtE)): l,r=r,l
                if isinstance(cmp,(ast.GtE,ast.LtE)): when = not when
            if op=='JN' and self.literal(l) is not None:
                # k < r iff not (r < k+1)
                l,r=r,ast.Constant(self.literal(l)+1)
                when=not when
            self.binary(l,r,True)
        else:
            self.expr(e)
            when = not when
        if when: self.emit(op,label)
        else:
            end = self.fresh()
            self.emit(op,end)
            self.emit('JMP',label)
            self.mark(end)

    def body(self,stmts,loop=None):
        for s in stmts:
            if isinstance(s,ast.Assign):
                t, = s.targets
                e = s.value
                if isinstance(e,ast.Call):
                    if e.func.id=='array':
                        n = e.args[0].value
                        base = self.alloc(n)
                        if t.id=='out': self.output=range(base,base+n)
                    else:
                        assert e.func.id=='alias'
                        base = self.arrays[e.args[0].id]+e.args[1].value
                    self.arrays[t.id]=base
                    continue
                addr = self.addr(t,0)
                if addr[1] and any(isinstance(v,ast.Subscript) for v in ast.walk(e)):
                    self.items.pop() # TAX
                    tmp=self.var('!index')
                    self.emit('STA',tmp)
                    self.expr(e)
                    val=self.var('!value')
                    self.emit('STA',val)
                    self.emit('LDA',tmp)
                    self.emit('TAX')
                    self.emit('LDA',val)
                else: self.expr(e)
                self.emit('STA',*addr)
            elif isinstance(s,ast.Expr):
                f = s.value.func.id
                if f=='halt': self.emit('HLT')
                elif f=='jump': self.emit('JMP',s.value.args[0].id)
                else:
                    ret=self.fresh()
                    self.calls[f].append(ret)
                    if self.frequency[f]>1:
                        self.emit('LDI',len(self.calls[f]))
                        self.emit('STA',self.var(('ret',f)))
                    self.emit('JMP',f)
                    self.mark(ret)
            elif isinstance(s,ast.If):
                alt,end=self.fresh(),self.fresh()
                self.branch(s.test,alt,False)
                self.body(s.body,loop)
                if s.orelse: self.emit('JMP',end)
                self.mark(alt)
                self.body(s.orelse,loop)
                self.mark(end)
            elif isinstance(s,ast.While):
                start,end=self.fresh(),self.fresh()
                self.mark(start)
                if self.literal(s.test)!=1: self.branch(s.test,end,False)
                self.body(s.body,(start,end))
                self.emit('JMP',start)
                self.mark(end)
            elif isinstance(s,ast.Break): self.emit('JMP',loop[1])
            elif isinstance(s,ast.Continue): self.emit('JMP',loop[0])
            else: raise ValueError(ast.dump(s))

    def compile(self,source):
        tree=ast.parse(source)
        self.frequency=Counter(e.func.id for e in ast.walk(tree) if isinstance(e,ast.Call))
        self.body([s for s in tree.body if not isinstance(s,ast.FunctionDef)])
        for f in tree.body:
            if isinstance(f,ast.FunctionDef):
                self.part=f.name
                self.mark(f.name)
                self.body(f.body)
                self.emit('JMP',('return',f.name))
        for f,sites in self.calls.items():
            self.part=f
            self.mark(('return',f))
            if len(sites)>1:
                self.emit('LDA',self.var(('ret',f)))
            for ret in sites[:-1]:
                self.emit('ADI',-1)
                self.emit('JZ',ret)
            self.emit('JMP',sites[-1])
        self.optimize()
        code=[]
        self.parts=Counter()
        for ins,part in self.items:
            if ins.op in isa.JUMP: ins=isa.Ins(ins.op,self.labels[ins.arg])
            code.append(ins)
            self.parts[part]+=1
        self.M=self.free-1
        return isa.Program(tuple(code),self.output,7000)

    def optimize(self):
        # Thread jump chains, remove dead code and redundant register reloads.
        while True:
            targets=set(self.labels.values())
            new=[]
            remap={}
            a=x=None
            dead=False
            for i,(ins,part) in enumerate(self.items):
                remap[i]=len(new)
                if i in targets: dead=False; a=x=None
                if dead: continue
                op,k=ins.op,ins.arg
                arg=(k,ins.indexed)
                if (op in ("TXA","LDI","LDA") and i+1<len(self.items) and
                        self.items[i+1][0].op in ("TXA","LDI","LDA")):
                    continue
                if op in isa.JUMP:
                    while k in self.labels:
                        nxt=self.items[self.labels[k]][0]
                        if nxt.op!='JMP' or nxt.arg==k: break
                        k=nxt.arg
                    if self.labels.get(k)==i+1: continue
                    ins=isa.Ins(op,k)
                if op=='LDA':
                    if a==arg: continue
                    if x==arg: ins=isa.Ins('TXA')
                    a=arg
                elif op=='STA':
                    if x==arg: x=None
                    a=arg
                elif op=='TAX':
                    if a is not None and x==a: continue
                    x=a if a and not a[1] else None
                    if a and a[1]: a=None
                elif op=='TXA': a=x
                elif op not in isa.JUMP: a=None
                new.append((ins,part))
                dead=op in ('JMP','HLT')
            if new==self.items: break
            self.items=new
            used={s.arg for s,p in new if s.op in isa.JUMP}
            self.labels={l:remap[i] for l,i in self.labels.items() if l in used}

def build():
    c=Compiler()
    p=c.compile(Path(__file__).with_name('prog').read_text())
    return p,c

if __name__=='__main__':
    p,c=build()
    print(len(p.code),c.M,c.parts)
