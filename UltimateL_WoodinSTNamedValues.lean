import UltimateL_WoodinSTNamedEnumeration

/-! A uniformizer for the *one* named enumeration relation gives
actual set-coded local ranks.  All natural indices are supplied by
a fixed countable family of real arguments. The selected enumerator
may vary between different real representatives of one degree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


structure GhSTChoice (w R θ H S F G : M.Domain) : Prop where
  graph : Fn0_d R R G
  good : ∀ x b, Rd_entry_d x b G → GhSTEnumRow (M:=M) H S w F x b
  test : GhBinaryTest Z w R θ (fun x b => Rd_entry_d x b G)

set_predicate GhSTDigit / ghSTDigit_m (w i n) in M using Z.1 :=
  ⟪∃ z ∈ w, (∀ a ∈ z, a ∈ a) ∧ rd_entry0_sat_l(z,n,i)⟫

set_predicate GhSTEntry / ghSTEntry_m (w i e a) in M using Z, Z.1 :=
  ⟪∃ n ∈ w, GhSTDigit(w,i,n) ∧ rd_entry0_sat_l(n,a,e)⟫

theorem gh_st_entry_delta {d} (w i e a : Term d) : (ghSTEntry_m w i e a).IsDelta0 :=
  .existsMem _ (.conj (.existsMem _ (.conj (.forallMem _ (.mem ..)) (rd_entry0_delta_l ..)))
    (rd_entry0_delta_l ..))

variable {w R θ H S F G i j n x b a e z : M.Domain} (real : Baire_d J w R)
    (choice : GhSTChoice Z w R θ H S F G)

include Z in
theorem gh_st_digit_iff (ez : ∀ a, ¬ M.mem a z) (zw : M.mem z w) :
    GhSTDigit (M:=M) w i n ↔ Rd_entry_d z n i := by
  refine ⟨?_,fun zn => ⟨z,zw,fun a az => (ez a az).elim,zn⟩⟩
  rintro ⟨y,_,empty,yn⟩
  have eq : y = z := Z.1.eq_of_same_members y z fun a =>
    ⟨fun h => (KP.mem_irrefl_d K a (empty a h)).elim,fun h => (ez a h).elim⟩
  exact eq ▸ yn

include real in
theorem gh_st_digit_list : ∃ L, Fn0_d w R L ∧ ∀ n i, Rd_entry_d n i L → GhSTDigit (M:=M) w i n := by
  obtain ⟨z,ez,zw⟩ := real.1.1.1
  obtainₛ (point) L,lf,read := ⟪n ∈ w ↦ i ∈ R |
    i ∈ R ∧ ∀ t ∈ w, rd_entry0_sat_l(t,n,i)⟫ using J
  case total =>
    intro n nw
    obtain ⟨i,fn,vals⟩ := ZF.exists_constantFunction Z J (source:=w) nw
    exact ⟨i,(real.2 _).mpr fn,fun t tw => (vals t n).mpr ⟨tw,rfl⟩⟩
  case unique =>
    intro n _ i j g h
    have fn := (real.2 _).mp g.1
    have jr := (real.2 _).mp h.1
    apply fn.1.1.eq_of_pairMember_iff Z.1 jr.1.1
    intro t a
    constructor
    · intro ta
      have tw := fn.input_mem_of_pairMember ta
      rw [fn.1.2 _ _ _ ta (g.2 t tw)]
      exact h.2 t tw
    intro ta
    have tw := jr.input_mem_of_pairMember ta
    rw [jr.1.2 _ _ _ ta (h.2 t tw)]
    exact g.2 t tw
  exact ⟨L,fn0_of_function_l K lf,fun n i ni =>
    (gh_st_digit_iff Z ez zw).mpr (((read n i).mp ni).2.2 z zw)⟩

set_predicate GhSTSelected / ghSTSelected_m (w F G i x a) in M using Z, Z.1 :=
  ⟪∃ b e, rd_entry0_sat_l(x,b,G) ∧ rd_entry0_sat_l(b,e,F) ∧ GhSTEntry(w,i,e,a)⟫

include choice in
theorem gh_st_selected_table {η B : M.Domain} (ff : Fn0_d R B F) (hh : H_d J η H) :
    ∃ L, ∀ i x a, GhSTValue (M:=M) L i x a ↔
      M.mem i R ∧ M.mem x R ∧ GhSTSelected (M:=M) w F G i x a := by
  obtain ⟨D,dom⟩ := ZF.exists_cartesianProduct Z J R R
  obtainₛ Y,uy := ⟪D ∪ H⟫
  obtainₛ L,_rel,read := ⟪p,a ∈ Y | ∃ i ∈ R, ∃ x ∈ R,
    kpair0_sat_l(p,i,x) ∧ GhSTSelected(w,F,G,i,x,a)⟫ using J
  refine ⟨L,fun i x a => ⟨?_,?_⟩⟩
  · rintro ⟨p,pair,pa⟩
    obtain ⟨_,_,u,ur,v,vr,q,sel⟩ := (read _ _).mp pa
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair q
    exact ⟨ur,vr,sel⟩
  rintro ⟨ir,xr,sel⟩
  obtain ⟨p,pair⟩ := J.total i x
  have tr := ZF.h_transitive_l J Z hh
  have ah : M.mem a H := by
    obtain ⟨b,e,xb,be,n,_,_,na⟩ := sel
    obtain ⟨e',_,be',_,T,_,_,c,ch,_,en⟩ := choice.good _ _ xb
    have eq := (fn0_function_l K ff).1.2 b e e' be be'
    subst e'
    exact tr c ch a (en.1.bound_l na).2
  exact ⟨_,pair,(read _ _).mpr ⟨(uy _).mpr (.inl ((dom _).mpr ⟨i,ir,x,xr,pair⟩)),
    (uy _).mpr (.inr ah),i,ir,x,xr,pair,sel⟩⟩

#print axioms gh_st_digit_list
#print axioms gh_st_selected_table
end UltimateL.Intro.RankMarker
