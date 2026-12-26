import UltimateL_WoodinGHTailGuard

/-! Both branches occur over every tail. The finite guards use
equal lengths; the comparison only inspects digits already present. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w I x y d h J₀ : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)

include hw idx in
theorem gh_tail_guards {B C : M.Domain} (g : GhTailGraphs Z I B C)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) :
    (GhClosedPair (M := M) w B x y ↔ GhTailPair (M := M) x y) ∧
    (GhClosedPair (M := M) w C y x ↔ GhTailPair (M := M) x y) := by
  have loc := gh_tail_local Z hw xf yf
  constructor
  · refine Iff.trans ?_ loc.symm
    exact ⟨fun h n s t nw sf sx tf ty =>
        ((g.2.2.1 s t).mp (h n s t nw sf sx tf ty)).2.2,
      fun h n s t nw sf sx tf ty => (g.2.2.1 s t).mpr
        ⟨(idx s).mpr ⟨n,nw,fn0_function_l K sf⟩,(idx t).mpr ⟨n,nw,fn0_function_l K tf⟩,
          h n s t nw sf sx tf ty⟩⟩
  · refine Iff.trans ?_ loc.symm
    exact ⟨fun h n s t nw sf sx tf ty =>
        ((g.2.2.2 t s).mp (h n t s nw tf ty sf sx)).2.2,
      fun h n t s nw tf ty sf sx => (g.2.2.2 t s).mpr
        ⟨(idx t).mpr ⟨n,nw,fn0_function_l K tf⟩,(idx s).mpr ⟨n,nw,fn0_function_l K sf⟩,
          h n s t nw sf sx tf ty⟩⟩

include Z hw in
theorem gh_tail_eq {z : M.Domain} (xf : Fn0_d w w x) (yf : Fn0_d w w y) (zf : Fn0_d w w z)
    (xy : GhTailPair (M := M) x y) (zy : GhTailPair (M := M) z y) : x = z := by
  apply xf.ext_l Z.1 zf
  intro i iw
  obtain ⟨j,suc,jw⟩ := hw.1.2 i iw
  obtain ⟨b,_,jb⟩ := yf.2.1 j jw
  obtain ⟨a,_,ia⟩ := xf.2.1 i iw
  obtain ⟨c,_,ic⟩ := zf.2.1 i iw
  exact ⟨b,xy i j a b suc ia jb ▸ ia,zy i j c b suc ic jb ▸ ic⟩

set_predicate GhConsValue / ghConsValue_m (w h x j b) in M :=
  ⟪(∀ i ∈ w, Formula.satisfies_isSuccessor_iff(j,i) → rd_entry0_sat_l(i,b,x)) ∧
    ((∀ i ∈ w, ¬ Formula.satisfies_isSuccessor_iff(j,i)) → GhEqual(b,h))⟫

include Z hw in
theorem gh_cons (xf : Fn0_d w w x) (zero : ∀ i, ¬ M.mem i d) (dw : M.mem d w)
    (hw' : M.mem h w) :
    ∃ y, Fn0_d w w y ∧ GhTailPair (M := M) x y ∧ Rd_entry_d d h y := by
  obtainₛ (point) y,yf,read := ⟪j ∈ w ↦ b ∈ w | GhConsValue(w,h,x,j,b)⟫ using J
  case value =>
    intro j _
    by_cases pred : ∃ i, M.mem i w ∧ M.SuccessorOf j i
    · obtain ⟨i,iw,suc⟩ := pred
      obtain ⟨b,bw,ib⟩ := xf.2.1 i iw
      refine ⟨b,bw,⟨?_,fun no => (no i iw suc).elim⟩,?_⟩
      · intro k _ s
        obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal K).mem iw) suc s
        exact ib
      · intro c m
        exact (fn0_function_l K xf).1.2 i b c ib (m.1 i iw suc)
    · have no i iw s := pred ⟨i,iw,s⟩
      exact ⟨h,hw',⟨fun i iw s => (no i iw s).elim,fun _ => rfl⟩,fun _ k => Eq.symm (k.2 no)⟩
  refine ⟨y,fn0_of_function_l K yf,?_,(read d h).mpr
    ⟨dw,fun i _ s => (zero i s.predecessor_mem).elim,fun _ => rfl⟩⟩
  intro i j a b suc ia jb
  exact (fn0_function_l K xf).1.2 i a b ia (((read j b).mp jb).2.1 i (xf.bound_l ia).1 suc)

#print axioms gh_tail_guards
#print axioms gh_tail_eq
#print axioms gh_cons
end UltimateL.Intro.RankMarker
