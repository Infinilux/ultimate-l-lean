import UltimateL_WoodinGHPoolRequest

/-! Encode a given internal tower as a real whose prefix rows
recover exactly that tower, at every internal natural number. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R θ P Q H I T D L F N x y s t n m i U V X : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (idx : Fseq_space_d J w w I)

variable (inj : M.IsSetInjectionFromTo J L D w) (nf : Fn0_d w D N)
    (good : ∀ n U, Rd_entry_d n U N → GhPoolEntry (M := M) w P n U)
    (ff : Fn0_d I D F)
    (decode : ∀ s n U, M.mem n w → Fn0_d n w s → GhRequested (M := M) w P D L n s U →
        Rd_entry_d s U F)

include hw inj nf in
theorem gh_encode_digits :
    ∃ y, Fn0_d w w y ∧ ∀ i n U, M.mem i w → M.SuccessorOf n i → Rd_entry_d n U N →
      ∃ k, Rd_entry_d i k y ∧ Rd_entry_d U k L := by
  obtainₛ (point) y,yf,h := ⟪i ∈ w ↦ k ∈ w | ∃ n ∈ w, Formula.satisfies_isSuccessor_iff(n,i) ∧
    ∃ U, rd_entry0_sat_l(n,U,N) ∧ rd_entry0_sat_l(U,k,L)⟫ using J
  case value =>
    intro i iw
    obtain ⟨n,ni,nw⟩ := hw.1.2 i iw
    obtain ⟨U,ud,nu⟩ := nf.2.1 n nw
    obtain ⟨k,kw,uk⟩ := inj.1.2.2 U ud
    refine ⟨k,kw,⟨n,nw,ni,U,nu,uk⟩,?_⟩
    rintro j ⟨m,_,mi,V,mv,vj⟩
    obtain rfl := Z.1.eq_of_same_members n m (fun a => (ni a).trans (mi a).symm)
    obtain rfl := (fn0_function_l K nf).1.2 _ _ _ nu mv
    exact inj.1.1.2 U k j uk vj
  refine ⟨y,fn0_of_function_l K yf,?_⟩
  intro i n U iw ni nu
  obtain ⟨k,_,uk⟩ := inj.1.2.2 U (nf.bound_l nu).2
  exact ⟨k,(h i k).mpr ⟨iw,n,(nf.bound_l nu).1,ni,U,nu,uk⟩,uk⟩

include hw inj nf good ff decode in
theorem gh_encode_tower :
    ∃ y, Fn0_d w w y ∧ GhAt (M := M) w y F N := by
  obtain ⟨y,yf,h⟩ := gh_encode_digits Z hw inj nf
  have row n U (nu : Rd_entry_d n U N) s (sf : Fn0_d n w s) (sy : M.MemberSubset s y) :
      Rd_entry_d s U F := by
    refine decode s n U (nf.bound_l nu).1 sf ⟨(nf.bound_l nu).2,good n U nu,?_⟩
    intro i ih ni
    have iw := hw.transitive K n (nf.bound_l nu).1 i ih
    obtain ⟨k,ik,uk⟩ := h i n U iw ni nu
    have r := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K yf).1).mpr sy
    exact ⟨k,(r.2 i k).mpr ⟨ih,ik⟩,uk⟩
  refine ⟨y,yf,fun n U => ?_⟩
  constructor
  · intro nu
    have nw := (nf.bound_l nu).1
    obtain ⟨s,f,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) nw
    have sf := fn0_of_function_l K f
    have sy := (ds_restrict_iff_l J f (fn0_function_l K yf).1).mp sc
    exact ⟨nw,s,sf,sy,row n U nu s sf sy⟩
  · rintro ⟨nw,s,sf,sy,su⟩
    obtain ⟨V,_,nv⟩ := nf.2.1 n nw
    exact ((fn0_function_l K ff).1.2 s V U (row n V nv s sf sy) su) ▸ nv

#print axioms gh_encode_digits
#print axioms gh_encode_tower
end UltimateL.Intro.RankMarker
