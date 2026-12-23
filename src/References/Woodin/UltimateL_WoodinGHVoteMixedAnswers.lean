import UltimateL_WoodinGHVoteAnswerProfile

/-! If no single real answers on a large set, every countable
family of tests admits a common nonempty domain on which almost
all answer sets and their relative complements meet exactly the
same tests. This uses no well-order of the reals or the columns. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)

/-- At every word in B, the answers form a nonempty proper
subset of L. Each test meeting L sees both answers and nonanswers. -/
def GhMixedAnswers (w R W H L B : M.Domain) : Prop :=
  M.MemberSubset L R ∧ ∃ z, M.mem z L ∧ ∀ d, M.mem d B →
    (∃ y, Rd_entry_d d y W) ∧ (∀ y, Rd_entry_d d y W → M.mem y L) ∧ ¬ Rd_entry_d d z W ∧
    ∀ i, M.mem i w → (∃ y, M.mem y L ∧ Rd_entry_d i y H) →
      (∃ y, M.mem y L ∧ Rd_entry_d i y H ∧ Rd_entry_d d y W) ∧
      (∃ y, M.mem y L ∧ Rd_entry_d i y H ∧ ¬ Rd_entry_d d y W)

include Z u cc in
set_option maxHeartbeats 1900000 in
theorem gh_mixed_answers (au : M.mem A U)
    (rangeW : ∀ d y, Rd_entry_d d y W → M.mem y R)
    (nonempty : ∀ d, M.mem d A → ∃ y, Rd_entry_d d y W)
    (miss : ∀ y, M.mem y R → ¬ ∃ C, M.mem C U ∧ ∀ d, M.mem d C → Rd_entry_d d y W)
    (H : M.Domain) :
    ∃ L B, M.mem B U ∧ M.MemberSubset B A ∧
      (∀ y, M.mem y L → ∃ d, M.mem d A ∧ Rd_entry_d d y W) ∧
      GhMixedAnswers (M := M) w R W H L B := by
  obtain ⟨C,cu,ca,pos⟩ := gh_answer_profile Z u cc R W H au
  obtainₛ L,read := ⟪y ∈ R | ∃ d ∈ C, rd_entry0_sat_l(d,y,W)⟫
  have inside d (dc' : M.mem d C) y (dy : Rd_entry_d d y W) : M.mem y L :=
    (read y).mpr ⟨rangeW d y dy,d,dc',dy⟩
  obtainₛ V,un := ⟪C ∪ R⟫
  obtainₛ N,_rel,test := ⟪d,y ∈ V | d ∈ C ∧ y ∈ L ∧ ¬ rd_entry0_sat_l(d,y,W)⟫ using J
  obtain ⟨D,du,dc',neg⟩ := gh_answer_profile Z u cc R N H cu
  have missAt y (yr : M.mem y R) : ∃ d, M.mem d D ∧ ¬ Rd_entry_d d y W := by
    apply Classical.byContradiction
    intro no
    exact miss y yr ⟨D,du,fun d dd => Classical.byContradiction fun h => no ⟨d,dd,h⟩⟩
  obtain ⟨e,ec⟩ := u.2.1 C cu
  obtain ⟨z,ez⟩ := nonempty e (ca e ec)
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtainₛ T,hit := ⟪d ∈ X | rd_entry0_sat_l(d,z,W)⟫
  obtainₛ S,cut := ⟪d ∈ X | d ∉ T⟫
  have su := (maximal_decides_d K pow u (show M.MemberSubset T X from
    fun d dt => ((hit d).mp dt).1) cut).resolve_left fun tu =>
      miss z (rangeW e z ez) ⟨T,tu,fun d dt => ((hit d).mp dt).2⟩
  obtain ⟨B,bu,bd,bs⟩ := u.1.2.2.2 D S du su
  have bc d (db : M.mem d B) := dc' d (bd d db)
  refine ⟨L,B,bu,fun d db => ca d (bc d db),?_,fun y yl => ((read y).mp yl).1,
    z,inside e ec z ez,?_⟩
  · intro y yl
    obtain ⟨_,d,h,dy⟩ := (read y).mp yl
    exact ⟨d,ca d h,dy⟩
  intro d db
  obtain ⟨dx,no⟩ := (cut d).mp (bs d db)
  refine ⟨nonempty d (ca d (bc d db)),inside d (bc d db),fun dz =>
    no ((hit d).mpr ⟨dx,dz⟩),?_⟩
  rintro i iw ⟨y,yl,iy⟩
  obtain ⟨yr,k,kc,ky⟩ := (read y).mp yl
  obtain ⟨a,_,ia,da⟩ := pos k d kc (bc d db) i iw ⟨y,yr,iy,ky⟩
  obtain ⟨j,jd,jy⟩ := missAt y yr
  have jc := dc' j jd
  have hitN := (test j y).mpr ⟨(un j).mpr (.inl jc),(un y).mpr (.inr yr),jc,yl,jy⟩
  obtain ⟨b,_,ib,nb⟩ := neg j d jd (bd d db) i iw ⟨y,yr,iy,hitN⟩
  obtain ⟨_,_,_,bl,notb⟩ := (test d b).mp nb
  exact ⟨⟨a,inside d (bc d db) a da,ia,da⟩,b,bl,ib,notb⟩

#print axioms gh_mixed_answers
end UltimateL.Intro.RankMarker
