import UltimateL_WoodinIssue30RepresentativeTransport
/-!
# Steel 6.6: identify the tower atoms and the two evaluation atoms

This uses the library Ft_rep_m and Ft_atom_d with a trace filter,
not the special quotient requiring a full-height generic filter.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K


def Value (r : Rep C w V X π K) (x : M.Domain) : Prop :=
  Eval (M:=M) (π r.support) (π r.graph) X x

namespace Prepared
variable (p : Prepared C w Λ V θ H b χ L B X) (map : MapOn X Φ π) (q : OnAtoms Φ)
include p map q

theorem verdict (r s : Rep C w V X π K) (ex : Value r x) (ey : Value s y)
    (i j : N.Domain) :
    Ft_atom_d J₀ (Verdict (M:=N) i j) r s ↔ Verdict (M:=M) (π i) (π j) x y := by
  have u := q.lift map r
  have v := q.lift map s
  have test a := q.atom (C:=C) map K i j r.support s.support r.graph s.graph a
  constructor
  · rintro ⟨a,ha,ar,as',ok⟩
    exact u.actual v ex ey ha ((q.order map _ _).mp ar) ((q.order map _ _).mp as')
      ((test a).mp ok)
  · intro yes
    obtain ⟨P,hp,pr,ps,ok⟩ := p.refine_atom map q.filters u.chosen v.chosen u.union v.union
      u.inGraph v.inGraph (map.in_range i) (map.in_range j) ex ey yes
    obtain ⟨a,rfl⟩ := (map.range _).mp hp.1
    exact ⟨a,hp,(q.order map _ _).mpr pr,(q.order map _ _).mpr ps,(test a).mpr ok⟩

theorem atoms (r s : Rep C w V X π K) (ex : Value r x) (ey : Value s y) :
    (Ft_atom_d J₀ Eq r s ↔ x = y) ∧ (Ft_atom_d J₀ N.mem r s ↔ M.mem x y) := by
  obtain ⟨i,hi⟩ := (map.range _).mp p.numbers.1
  obtain ⟨j,hj⟩ := (map.range _).mp p.lambdaX
  have diff : π i ≠ π j := by
    rw [hi,hj]
    intro h
    exact KP.mem_irrefl_d k Λ (h ▸ p.above)
  have ne : i ≠ j := fun h => diff (congrArg π h)
  have eq : Verdict (M:=N) i i = Eq := by
    funext u v
    exact propext (by simp [Verdict])
  have mem : Verdict (M:=N) i j = N.mem := by
    funext u v
    exact propext (by simp [Verdict,ne])
  constructor
  · rw [←eq,p.verdict map q r s ex ey i i]
    simp [Verdict]
  · rw [←mem,p.verdict map q r s ex ey i j]
    simp [Verdict,diff]

theorem range_iff (K : N.Models KP) (im : Image C w Λ H X Y)
    (ey : Bh_elem_d I w H Y) (sub : M.MemberSubset X Y) (x : M.Domain) :
    M.mem x Y ↔ ∃ r : Rep C w V X π K, Value r x := by
  constructor
  · intro hx
    obtain ⟨U,a,f,u,ev⟩ := p.represented im hx
    obtain ⟨r,rs,_,rg⟩ := q.pull map K u
    exact ⟨r,by unfold Value; rw [rs,rg];exact ev⟩
  · rintro ⟨r,e⟩
    exact p.arbitrary map q.filters im ey sub (q.lift map r) e

theorem constants (K : N.Models KP) (cond : Ct_cond_d I w V b) (z : N.Domain) :
    ∃ r : Rep C w V X π K, Ft_const_d (kp_pair_l K) z r := by
  have sel := p.start cond
  obtain ⟨U,t,un,_,_⟩ := sel.2.2
  obtain ⟨f,fx,fn,cte⟩ := p.constant sel.1 cond.1.1 (map.in_range z)
  have g := fn0_function_l k fn
  have r : GroundRep C w V X U b f := ⟨sel,un,fx,g.1,g.2.1⟩
  obtain ⟨r',_,rb,rg⟩ := q.pull map K r
  refine ⟨r',(q.constant (C:=C) map K _ _ _).mpr ?_⟩
  rw [rb,rg]
  exact cte

omit p in
theorem constant_value (r : Rep C w V X π K) (z : N.Domain) (h : Ft_const_d J₀ z r) :
    Value r (π z) := by
  have u := q.lift map r
  obtain ⟨t,ta,tr⟩ := u.chosen.trace u.union
  exact ⟨t,tr,(q.constant (C:=C) map K _ _ _).mp h t ta⟩

end Prepared
#print axioms Prepared.atoms
#print axioms Prepared.range_iff
#print axioms Prepared.constants
end UltimateL.Intro.WeakCollapse.Steel66
