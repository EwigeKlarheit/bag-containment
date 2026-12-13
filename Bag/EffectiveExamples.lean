import Bag.EffectiveFlat

/- Literal binder lists and fact tables, independent of the reduction. -/
namespace Bag.Effective.Flat.Examples

def unary : Atom Term := (0,[.inl 0])
def once : Code := ([0],[],[unary])
def twice : Code := ([0],[],[unary,unary])
def single : Trial := (1,[],[((0,[0]),2)])

theorem repeated :
    (count false 0 twice single,count false 0 once single) = (4,2) ∧
    (count true 0 twice single,count true 0 once single) = (1,1) := by decide +kernel

def edge (i j : ℕ) : Atom Term := (0,[.inl i,.inl j])
def arc : Code := ([0,1],[],[edge 0 1])
def path : Code := ([0,1,2],[],[edge 0 1,edge 1 2])
def graph : Trial := (2,[],[((0,[0,1]),1)])

theorem orientation :
    (count false 0 arc graph,count false 0 path graph) = (1,0) ∧
    (count true 0 arc graph,count true 0 path graph) = (1,0) := by decide +kernel

#print axioms repeated
#print axioms orientation
end Bag.Effective.Flat.Examples
