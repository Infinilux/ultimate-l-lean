import UltimateL_WoodinGHCodedMeasureValidity
import YesMetaZFC.SetTheory.KP.Kuratowski

/-! The test-sequence part of accuracy of the GH coded measure model.
A sequence of measure-one sets is encoded by its point–index incidence
matrix on a product of the index and carrier; no smallness assumption
on the set of *all* measure-one sets is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
open UltimateL.Sealing
universe u v
variable {K : Structure.{u}} {M : Structure.{v}}
variable (k : K.Models KP) (Z : M.Models ZF) (e : FullMap K M)
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GHMatrixRow_d / ghMatrixRow_m (D T i a) in K :=
  ⟪∀ x ∈ D, x ∈ a ↔ ∃ t ∈ T, kpair0_sat_l(t,i,x)⟫

theorem ghMatrixRow_delta_l {n} (D T i a : Term n) :
    (ghMatrixRow_m D T i a).IsDelta0 :=
  .forallMem _ (.iff (.mem _ _) (.existsMem _ (kpair0_delta_l ..)))

include k Z in
/-- Subject only to covered subsets of the index-by-carrier product,
pull an arbitrary ambient function into a covered set of old subsets
back as the exact same function graph. The inner construction is KP
bounded separation, not Replacement on an assumed recovered family. -/
theorem gh_coded_measure_sequence_of_incidence_cover {ν D U B : K.Domain} {F : M.Domain}
    (prod : K.IsCartesianProduct I B ν D)
    (bounds : ∀ a, K.mem a U → K.MemberSubset a D)
    (covered : ∀ T, M.MemberSubset T (e.map B) → ∃ t : K.Domain, e.map t = T)
    (ff : Fn0_d (e.map ν) (e.map U) F) :
    ∃ f : K.Domain, Fn0_d ν U f ∧ e.map f = F := by
  let k' := ZF.modelsKP Z
  let D' := e.map D
  let ν' := e.map ν
  let U' := e.map U
  let B' := e.map B
  have img := image_product_l (hEN := Z.1) (hPN := KP.exists_pair k')
    e.map e.inj e.full prod
  obtainₛ T, m := ⟪t ∈ B' | ∃ i ∈ ν', ∃ x ∈ D',
      kpair0_sat_l(t,i,x) ∧ ∃ a ∈ U', rd_entry0_sat_l(i,a,F) ∧ x ∈ a⟫ using J
  obtain ⟨t,eq⟩ := covered T (fun p hp => ((m p).mp hp).1)
  have observed {i a : K.Domain} (hi : K.mem i ν) (ha : K.mem a U)
      (row : Rd_entry_d (e.map i) (e.map a) F) :
      GHMatrixRow_d D t i a := by
    intro x hx
    constructor
    · intro xa
      obtain ⟨p,pr⟩ := I.total i x
      have bp := (img (e.map p)).mpr ⟨e.map i,e.mem.mpr hi,e.map x,e.mem.mpr hx,
        image_kpair_l e.map e.full pr⟩
      have hit := (m (e.map p)).mpr ⟨bp,e.map i,e.mem.mpr hi,e.map x,e.mem.mpr hx,
        image_kpair_l e.map e.full pr,e.map a,e.mem.mpr ha,row,e.mem.mpr xa⟩
      exact ⟨p,e.mem.mp (eq ▸ hit),pr⟩
    · rintro ⟨p,pt,pr⟩
      obtain ⟨_,i',_,x',_,pr',a',_,ia',xa'⟩ := (m (e.map p)).mp (eq ▸ e.mem.mpr pt)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr' (image_kpair_l e.map e.full pr)
      have aeq := (fn0_function_l k' ff).1.2 _ _ _ ia' row
      exact e.mem.mp (aeq ▸ xa')
  have single {i a b : K.Domain} (ha : K.mem a U) (hb : K.mem b U)
      (g : GHMatrixRow_d D t i a) (h : GHMatrixRow_d D t i b) : a = b :=
    k.1.eq_of_same_members a b (fun x => ⟨fun xa =>
      (h x (bounds a ha x xa)).mpr ((g x (bounds a ha x xa)).mp xa),
      fun xb => (g x (bounds b hb x xb)).mpr ((h x (bounds b hb x xb)).mp xb)⟩)
  obtainₛ L, l := ⟪ν ×ₖ U⟫
  obtainₛ G, gs := ⟪p ∈ L | ∃ i ∈ ν, ∃ a ∈ U,
      kpair0_sat_l(p,i,a) ∧ GHMatrixRow_d(D,t,i,a)⟫ via₀ k
  have reads {i a : K.Domain} : Rd_entry_d i a G ↔
      K.mem i ν ∧ K.mem a U ∧ GHMatrixRow_d D t i a := by
    constructor
    · rintro ⟨p,pr,hp⟩
      obtain ⟨_,i',hi,a',ha,pr',cla⟩ := (gs p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l K pr' pr
      exact ⟨hi,ha,cla⟩
    · rintro ⟨hi,ha,cla⟩
      obtain ⟨p,pr⟩ := I.total i a
      exact ⟨p,pr,(gs p).mpr ⟨(l p).mpr ⟨i,hi,a,ha,pr⟩,i,hi,a,ha,pr,cla⟩⟩
  have gF : Fn0_d ν U G := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨_,i,hi,a,ha,pr,_⟩ := (gs p).mp hp
      exact ⟨i,hi,a,ha,pr⟩
    · intro i hi
      obtain ⟨v,hv,iv⟩ := ff.2.1 (e.map i) (e.mem.mpr hi)
      obtain ⟨a,ha,rfl⟩ := (e.full U v).mp hv
      exact ⟨a,ha,reads.mpr ⟨hi,ha,observed hi ha iv⟩⟩
    · intro i _ a ha b hb ia ib
      exact single ha hb (reads.mp ia).2.2 (reads.mp ib).2.2
  refine ⟨G,gF,Z.1.eq_of_same_members _ _ (fun p => ⟨?_,?_⟩)⟩
  · intro pg
    obtain ⟨q,qG,rfl⟩ := (e.full G p).mp pg
    obtain ⟨_,i,hi,a,ha,qa,ga⟩ := (gs q).mp qG
    obtain ⟨b,hb,ib⟩ := ff.2.1 (e.map i) (e.mem.mpr hi)
    obtain ⟨c,hc,rfl⟩ := (e.full U b).mp hb
    have eq := single ha hc ga (observed hi hc ib)
    subst c
    obtain ⟨p,pa,pF⟩ := ib
    exact (kpair_unique_l M Z.1 pa (image_kpair_l e.map e.full qa)) ▸ pF
  · intro pf
    obtain ⟨i,hi,a,ha,pa⟩ := ff.1 p pf
    obtain ⟨i₀,in₀,rfl⟩ := (e.full ν i).mp hi
    obtain ⟨a₀,an₀,rfl⟩ := (e.full U a).mp ha
    obtain ⟨q,qa,qG⟩ := reads.mpr ⟨in₀,an₀,observed in₀ an₀ ⟨p,pa,pf⟩⟩
    have ep := kpair_unique_l M Z.1 (image_kpair_l e.map e.full qa) pa
    exact (e.full G p).mpr ⟨q,qG,ep⟩

include k Z in
/-- Short-intersection completeness itself is correct in the larger
model when its whole bounded incidence matrix is present in the code.
No coverage of all functions in the ambient model is assumed. -/
theorem gh_ambient_completeness_of_coded_incidence {κ D U : K.Domain}
    (bounds : ∀ a, K.mem a U → K.MemberSubset a D)
    (complete : Ed_complete_d κ D U)
    (covered : ∀ ν, K.mem ν κ → ∀ B, K.IsCartesianProduct I B ν D →
      ∀ T, M.MemberSubset T (e.map B) → ∃ t : K.Domain, e.map t = T) :
    Ed_complete_d (e.map κ) (e.map D) (e.map U) := by
  intro ν hν F ff
  obtain ⟨n,hn,rfl⟩ := (e.full κ ν).mp hν
  obtainₛ B, prod := ⟪n ×ₖ D⟫
  obtain ⟨f,fF,rfl⟩ := gh_coded_measure_sequence_of_incidence_cover k Z e prod
    bounds (covered n hn B prod) ff
  obtain ⟨r,ru,law⟩ := complete n hn f fF
  have move (x : K.Domain) : Ed_all_d n U f x ↔ Ed_all_d (e.map n) (e.map U) (e.map f) (e.map x) := by
    transferₛ via e.map using [e.inj,e.full,k.1,Z.1] reading ed_all_sat_l
  refine ⟨e.map r,e.mem.mpr ru,fun x => ⟨?_,?_⟩⟩
  · intro xr
    obtain ⟨a,ar,rfl⟩ := (e.full r x).mp xr
    have read := (law a).mp ar
    exact ⟨e.mem.mpr read.1,(move a).mp read.2⟩
  · rintro ⟨xd,all⟩
    obtain ⟨a,ad,rfl⟩ := (e.full D x).mp xd
    exact e.mem.mpr ((law a).mpr ⟨ad,(move a).mpr all⟩)

#print axioms gh_coded_measure_sequence_of_incidence_cover
#print axioms gh_ambient_completeness_of_coded_incidence
end UltimateL.Intro.RankMarker
