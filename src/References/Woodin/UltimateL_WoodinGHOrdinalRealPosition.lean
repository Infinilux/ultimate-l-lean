import UltimateL_WoodinGHPathRich
import UltimateL_WoodinGHPoolOrder

/-! A fixed formula selecting an OD Baire real from its countable ordinal
position in the ambient least-OD-code order. The formula's truth is
not claimed absolute to arbitrary hereditarily countable carriers. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhOrdinalReal / ghOrdinalReal_m (i x) in M using J :=
  ⟪∃ w R D T, baire_sat_l(w,R) ∧ (∀ y, y ∈ D ↔ y ∈ R ∧ Od_d(y)) ∧
    Formula.satisfies_isRelation_iff(T) ∧
    (∀ y z, rd_entry0_sat_l(y,z,T) ↔ y ∈ D ∧ z ∈ D ∧ Od_lt_d(y,z)) ∧
    x ∈ D ∧ Formula.satisfies_isWellOrderCollapseValue_iff(T,D,x,i)⟫

noncomputable def ghOrdinalRead : Formula 1 2 :=
  ghOrdinalReal_m (.bound 1) .newest

theorem gh_ordinal_read_closed : ghOrdinalRead.FreeClosed := by
  exact ghOrdinalReal_m_freeClosed _ _ rfl rfl

variable {w R x i : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)

include real ad dc in
set_option maxHeartbeats 1800000 in
theorem gh_ordinal_real_position (xr : M.mem x R) (od : Od_d x) :
    ∃ i, M.IsOrdinal i ∧ M.CardinalLessOrEqual J i w ∧
      ∀ y, GhOrdinalReal Z i y ↔ y = x := by
  obtainₛ D,d := ⟪y ∈ R | Od_d(y)⟫
  have each y (h : M.mem y D) := ((d y).mp h).2
  obtainₛ T,rel,read := ⟪y,z ∈ D | Od_lt_d(y,z)⟫ using J
  have order : M.IsSetCodedWellOrder J T D := by
    refine ⟨⟨rel.1,⟨⟨fun z _ zz => od_lt_irrefl_l J Z z ((read z z).mp zz).2.2,?_⟩,?_⟩⟩,?_⟩
    · intro u hu v _ z hz uv vz
      exact (read u z).mpr ⟨hu,hz,od_lt_trans_l J Z ((read u v).mp uv).2.2 ((read v z).mp vz).2.2⟩
    · intro u hu v hv
      rcases od_lt_compare_l J Z (each u hu) (each v hv) with rfl|lt|gt
      · exact .inl (fun _ => Iff.rfl)
      · exact .inr (.inl ((read u v).mpr ⟨hu,hv,lt⟩))
      · exact .inr (.inr ((read v u).mpr ⟨hv,hu,gt⟩))
    · intro S sub ne
      obtain ⟨u,us,least⟩ := od_lt_least_l J Z (fun v hv => each v (sub v hv)) ne
      refine ⟨u,us,fun v vs => ?_⟩
      rcases least v vs with rfl|lt
      · exact .inl (fun _ => Iff.rfl)
      · exact .inr ((read u v).mpr ⟨sub u us,sub v vs,lt⟩)
  obtain ⟨β,typ,_⟩ := ZF.wellOrderType_existsUnique Z J order
  have ob := typ.isOrdinal Z J order
  obtain ⟨F,col,ran⟩ := typ
  have ff : M.IsSetFunctionFromTo J F D β :=
    ⟨col.1,col.2.1,fun z hz => ((col.2.1 z).mp hz).imp
      fun j zj => ⟨(ran j).mpr ⟨z,zj⟩,zj⟩⟩
  have bij : M.IsSetBijectionFromTo J F D β := ⟨⟨ff,col.isSetInjective Z J order⟩,
    fun j hj => ((ran j).mp hj).imp fun z zj => ⟨ff.input_mem_of_pairMember zj,zj⟩⟩
  obtain ⟨_,inv⟩ := ZF.exists_inverseBijection Z J bij
  obtain ⟨_,cnt⟩ := gh_od_reals_countable Z real ad dc (D:=D) (fun y h => ((d y).mp h).1) each
  have xd := (d x).mpr ⟨xr,od⟩
  obtain ⟨i,hi,xi⟩ := ff.2.2 x xd
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J (ob.transitive i hi)
  obtain ⟨_,comp⟩ := ZF.exists_compositionInjection Z J inc inv.1
  refine ⟨i,ob.mem hi,ZF.exists_compositionInjection Z J comp cnt,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨w',R',D',T',real',ds,rel',ts,yd,cv⟩
    obtain rfl := real'.1.eq_l Z.1 real.1
    obtain rfl := baire_unique_l J Z.1 real' real
    obtain rfl := Z.1.eq_of_same_members D' D (fun u => (ds u).trans (d u).symm)
    obtain rfl := rel'.eq_of_pairMember_iff Z.1 rel.1
      (fun u v => (ts u v).trans (read u v).symm)
    obtain ⟨j,_,yj⟩ := ff.2.2 y yd
    obtain ⟨_,_,uq⟩ := ZF.wellOrderCollapseValue_existsUnique Z J order y yd
    obtain rfl := (uq _ (col.collapseValue_of_pairMember Z J order yd yj)).trans (uq _ cv).symm
    exact bij.1.2 y x _ yj xi
  · rintro rfl
    exact ⟨w,R,D,T,real,d,rel.1,read,xd,col.collapseValue_of_pairMember Z J order xd xi⟩

#print axioms gh_ordinal_real_position
end UltimateL.Intro.RankMarker
