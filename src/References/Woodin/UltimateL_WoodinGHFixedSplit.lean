import UltimateL_WoodinGHPackedPath

/-! With the two actual clock reals as parameters, all tag tests are bounded. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {ω R l h P Q F θ a b t u x y c p q i : M.Domain} (real : Baire_d J ω R)
    (clock : GhDigits Z ω l h) (prod : M.IsCartesianProduct J Q R R)

set_predicate GhReadPart / ghReadPart_m (w E r x) in M :=
  ⟪∀ i ∈ w, ∀ v ∈ w, rd_entry0_sat_l(i,v,x) ↔
    ∃ j ∈ w, rd_entry0_sat_l(i,j,E) ∧ rd_entry0_sat_l(j,v,r)⟫

theorem ghReadPart_delta {n} (w E r x : Term n) : (ghReadPart_m w E r x).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

include real in
theorem gh_read_part {E r : M.Domain} (ef : M.IsSetFunctionFromTo J E ω ω)
    (rr : M.mem r R) (xr : M.mem x R) : GhReadPart ω E r x ↔ Re_d J E r x := by
  have xf := (real.2 x).mp xr
  have rf := (real.2 r).mp rr
  constructor
  · intro law
    refine ⟨xf.1.1,fun i v => ?_⟩
    constructor
    · intro iv
      obtain ⟨j,_,ij,jv⟩ := (law i (xf.input_mem_of_pairMember iv) v
        (xf.output_mem_of_pairMember iv)).mp iv
      exact ⟨j,ij,jv⟩
    · rintro ⟨j,ij,jv⟩
      exact (law i (ef.input_mem_of_pairMember ij) v (rf.output_mem_of_pairMember jv)).mpr
        ⟨j,ef.output_mem_of_pairMember ij,ij,jv⟩
  · intro law i _ v _
    exact (law.2 i v).trans ⟨fun ⟨j,ij,jv⟩ => ⟨j,ef.output_mem_of_pairMember ij,ij,jv⟩,
      fun ⟨j,_,ij,jv⟩ => ⟨j,ij,jv⟩⟩

set_predicate GhFixedSplit / ghFixedSplit_m (w l h p x y) in M :=
  ⟪GhReadPart(w,l,p,x) ∧ GhReadPart(w,h,p,y)⟫

theorem ghFixedSplit_delta {n} (w l h p x y : Term n) : (ghFixedSplit_m w l h p x y).IsDelta0 :=
  .conj (ghReadPart_delta ..) (ghReadPart_delta ..)

include real clock in
theorem gh_fixed_split (pr : M.mem p R) (xr : M.mem x R) (yr : M.mem y R) :
    GhFixedSplit ω l h p x y ↔ GhSplit Z ω p x y := by
  unfold GhFixedSplit
  rw [gh_read_part Z real clock.1 pr xr,gh_read_part Z real clock.2.1 pr yr]
  refine ⟨fun ⟨a,b⟩ => ⟨l,h,clock,a,b⟩,?_⟩
  rintro ⟨_,_,clock',a,b⟩
  obtain ⟨rfl,rfl⟩ := gh_digits_eq Z real.1 clock clock'
  exact ⟨a,b⟩

set_predicate GhFixedTag / ghFixedTag_m (w R l h a p x q) in M :=
  ⟪∃ r ∈ R, GhFixedSplit(w,l,h,p,a,r) ∧ GhFixedSplit(w,l,h,r,x,q)⟫

theorem ghFixedTag_delta {n} (w R l h a p x q : Term n) :
    (ghFixedTag_m w R l h a p x q).IsDelta0 :=
  .existsMem _ (.conj (ghFixedSplit_delta ..) (ghFixedSplit_delta ..))

include real clock in
theorem gh_fixed_tag (ar : M.mem a R) (pr : M.mem p R) (xr : M.mem x R) (qr : M.mem q R) :
    GhFixedTag ω R l h a p x q ↔ GhTagPair Z ω R a p x q :=
  exists_congr fun _ => and_congr_right fun rr =>
    and_congr (gh_fixed_split Z real clock pr ar rr) (gh_fixed_split Z real clock rr xr qr)

set_predicate GhFixedRun / ghFixedRun_m (Q P c x y) in M :=
  ⟪∃ q ∈ Q, kpair0_sat_l(q,c,x) ∧ rd_entry0_sat_l(q,y,P)⟫

theorem ghFixedRun_delta {n} (Q P c x y : Term n) : (ghFixedRun_m Q P c x y).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

include prod in
theorem gh_fixed_run (cr : M.mem c R) (xr : M.mem x R) :
    GhFixedRun Q P c x y ↔ GhRun (M := M) P c x y :=
  ⟨fun ⟨q,_,tag,hit⟩ => ⟨q,tag,hit⟩,
    fun ⟨q,tag,hit⟩ => ⟨q,(prod q).mpr ⟨c,cr,x,xr,tag⟩,tag,hit⟩⟩

#print axioms ghReadPart_delta
#print axioms gh_read_part
#print axioms ghFixedSplit_delta
#print axioms gh_fixed_split
#print axioms ghFixedTag_delta
#print axioms gh_fixed_tag
#print axioms ghFixedRun_delta
#print axioms gh_fixed_run
end UltimateL.Intro.RankMarker
