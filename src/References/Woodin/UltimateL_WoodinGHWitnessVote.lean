import UltimateL_WoodinGHWitnessDigitExit
import UltimateL_WoodinGHDigitRange

/-! A multivalued approximation to a subset of an internally
enumerated set. A test for one bit need only succeed somewhere
in each measure-one set. There is no choice of approximants. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable (ultra : Maximal_d (ℳ:=M) D V) (cc : FilterZF.Cc_d w D V)

def GhBitTest (F x p a : M.Domain) : Prop :=
  (∃ y, Rd_entry_d a y F) ∧
    ∀ y, Rd_entry_d a y F → (M.mem p y ↔ M.mem p x)

include Z ultra cc in
set_option maxHeartbeats 1600000 in
theorem gh_witness_vote (xc : M.MemberSubset x C)
    (list : ∀ p, M.mem p C → ∃ i, M.mem i w ∧ Rd_entry_d i p E)
    (single : ∀ i p q, Rd_entry_d i p E → Rd_entry_d i q E → p = q)
    (nonempty : ∃ p, M.mem p C)
    (range : ∀ a y, Rd_entry_d a y F → M.MemberSubset y C)
    (test : ∀ p, M.mem p C → ∀ B, M.mem B V →
      ∃ a, M.mem a B ∧ GhBitTest (M:=M) F x p a) :
    ∃ H, M.mem H V ∧ ∀ a, M.mem a H →
      Rd_entry_d a x F ∧ ∀ y, Rd_entry_d a y F → y = x := by
  obtainₛ L,l := ⟪a ∈ D | (∃ y, rd_entry0_sat_l(a,y,F)) ∧
    ∀ y, rd_entry0_sat_l(a,y,F) → y = x⟫
  refine ⟨L,?_,fun a al => ?_⟩
  case refine_2 =>
    obtain ⟨_,⟨y,ay⟩,all⟩ := (l a).mp al
    exact ⟨all y ay ▸ ay,all⟩
  apply Classical.byContradiction
  intro neg
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ N,cut := ⟪a ∈ D | a ∉ L⟫
  have nv := (maximal_decides_d K pow ultra (show M.MemberSubset L D from
    fun a al => ((l a).mp al).1) cut).resolve_left neg
  obtainₛ W,u := ⟪D ∪ w⟫
  obtainₛ Q,_rel,read := ⟪a,i ∈ W | ∃ p ∈ C, rd_entry0_sat_l(i,p,E) ∧
    ¬ ((∃ y, rd_entry0_sat_l(a,y,F)) ∧ ∀ y, rd_entry0_sat_l(a,y,F) → (p ∈ y ↔ p ∈ x))⟫ using J
  have total a (an : M.mem a N) : ∃ i, M.mem i w ∧ Rd_entry_d a i Q := by
    obtain ⟨ad,miss⟩ := (cut a).mp an
    apply Classical.byContradiction
    intro no
    have each p (pc : M.mem p C) : GhBitTest (M:=M) F x p a := by
      obtain ⟨i,iw,ip⟩ := list p pc
      exact Classical.byContradiction fun fail =>
        no ⟨i,iw,(read a i).mpr ⟨(u a).mpr (.inl ad),(u i).mpr (.inr iw),p,pc,ip,fail⟩⟩
    obtain ⟨p,pc⟩ := nonempty
    refine miss ((l a).mpr ⟨ad,(each p pc).1,fun y ay => Z.1.eq_of_same_members y x fun t => ?_⟩)
    exact ⟨fun ty => (each t (range a y ay t ty)).2 y ay |>.mp ty,
      fun tx => (each t (xc t tx)).2 y ay |>.mpr tx⟩
  obtain ⟨i,_,B,bv,bad⟩ := gh_stable_digit Z ultra cc nv total
  obtain ⟨b,bb⟩ := ultra.2.1 B bv
  obtain ⟨_,_,p,pc,ip,_⟩ := (read b i).mp (bad b bb)
  obtain ⟨a,ab,h⟩ := test p pc B bv
  obtain ⟨_,_,q,_,iq,fail⟩ := (read a i).mp (bad a ab)
  obtain rfl := single i p q ip iq
  exact fail h

include real ultra cc in
theorem gh_witness_vote_real (xr : M.mem x R) (range : ∀ a y, Rd_entry_d a y F → M.mem y R)
    (test : ∀ p, (∃ r, M.mem r R ∧ M.mem p r) → ∀ B, M.mem B V →
      ∃ a, M.mem a B ∧ GhBitTest (M:=M) F x p a) :
    ∃ H, M.mem H V ∧ ∀ a, M.mem a H →
      Rd_entry_d a x F ∧ ∀ y, Rd_entry_d a y F → y = x := by
  obtain ⟨C,E,hc,_,ef,list⟩ := gh_digit_range Z real.1
  have sub y (yr : M.mem y R) := hc.2 y (fn0_of_function_l K ((real.2 y).mp yr))
  obtainₛ L,law := ⟪p ∈ C | ∃ r ∈ R, p ∈ r⟫
  have small y (yr : M.mem y R) : M.MemberSubset y L :=
    fun p py => (law p).mpr ⟨sub y yr p py,y,yr,py⟩
  obtain ⟨i,_,iw⟩ := real.1.1.1
  obtain ⟨_,_,p,_,px⟩ := ((real.2 x).mp xr).2.2 i iw
  exact gh_witness_vote Z ultra cc (small x xr)
    (fun p pl => list p ((law p).mp pl).1) (fn0_function_l K ef).1.2
    ⟨p,small x xr p px⟩ (fun a y ay => small y (range a y ay))
    (fun p pl => test p ((law p).mp pl).2)

#print axioms gh_witness_vote
#print axioms gh_witness_vote_real
end UltimateL.Intro.RankMarker
