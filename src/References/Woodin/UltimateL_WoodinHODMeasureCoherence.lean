import UltimateL_WoodinHODMeasureFamily
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalTower
import YesMetaZFC.Model.SetTheory.Internal.TruthImage

/-! Finite-word coherence survives taking the actual set-presented HOD
trace of an OD tower. Although HOD need not contain the ambient
ultrafilters, it contains all the same finite words and every particular
prefix inverse image of one of its own subsets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF LargeCardinal
open UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

private def hinc : FullMap H M :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
    ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

private theorem sub_iff {a b : H.Domain} :
    H.MemberSubset a b ↔ M.MemberSubset a.val b.val :=
  ⟨fun sub x hx => sub ⟨x,hod_transitive_l a.property hx⟩ hx,
    fun sub x hx => sub x.val hx⟩

include Z in
theorem hod_paired_finite_words {w p n : H.Domain} (hw : H.IsOmega w) (nw : H.mem n w) :
    ∃ X : H.Domain, Rq_words_d n p X ∧ Rq_words_d n.val p.val X.val := by
  let hZF := W
  let e := hinc Z
  obtainₛ X, words := ⟪n ⟶ p⟫ using I
  have short := (rq_words_l W).mpr words
  have ow := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw
  exact ⟨X,short,(rq_words_l Z).mpr (image_finite_space_l e.map e.inj e.full W Z hw ow nw words)⟩

include Z in
private theorem prefix_absolute {Y D : H.Domain} :
    ∃ E : H.Domain,
      (∀ y, H.mem y E ↔ H.mem y Y ∧ ∃ r, H.mem r D ∧ H.MemberSubset r y) ∧
      ∀ y, M.mem y E.val ↔ M.mem y Y.val ∧ ∃ r, M.mem r D.val ∧ M.MemberSubset r y := by
  let hZF := W
  obtainₛ E, law := ⟪y ∈ Y | ∃ r ∈ D, r ⊆ y⟫
  refine ⟨E,law,fun y => ⟨?_,?_⟩⟩
  · intro ey
    obtain ⟨hy,r,hr,sub⟩ := (law ⟨y,hod_transitive_l E.property ey⟩).mp ey
    exact ⟨hy,r.val,hr,(sub_iff Z).mp sub⟩
  · rintro ⟨hy,r,hr,sub⟩
    exact (law ⟨y,hod_transitive_l Y.property hy⟩).mpr
      ⟨hy,⟨r,hod_transitive_l D.property hr⟩,hr,(sub_iff Z).mpr sub⟩

set_option maxHeartbeats 80000 in
include Z in
/-- One complete coherent HOD tower, with every measure the literal
restriction of its original ambient row. Supports of the finite words
are unchanged. No two independent choices of the HOD trace are made. -/
theorem hod_coherent_measure_tower_trace {w p k : H.Domain} {C N : M.Domain}
    (hw : H.IsOmega w) (od : Od_d N) (fn : Fn0_d w.val C N)
    (coh : Td_coherent_tower_d p.val N)
    (measures : ∀ n U, Rd_entry_d n U N → ∃ X, Rq_words_d n p.val X ∧
      Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U) :
    ∃ G B : H.Domain, Fn0_d w B G ∧
      (∀ n U : H.Domain, Rd_entry_d n U G ↔ MeasureHODRow_d N n.val U.val) ∧
      Td_coherent_tower_d p G ∧
      ∀ n U, Rd_entry_d n U G → ∃ X, Rq_words_d n p X ∧
        Maximal_d (ℳ := H) X U ∧ Ed_complete_d k X U := by
  obtain ⟨G,B,fg,row⟩ := hod_measure_family_trace Z od fn
  refine ⟨G,B,fg,row,?_,?_⟩
  · intro n m U V nU mV nm
    obtain ⟨u,nu,ut⟩ := (row n U).mp nU
    obtain ⟨v,mv,vt⟩ := (row m V).mp mV
    obtain ⟨X,Y,sX,sY,push⟩ := coh n.val m.val u v nu mv
      ((sub_iff Z).mp nm)
    obtain ⟨X',xs,xa⟩ := hod_paired_finite_words Z (p := p) hw (fg.bound_l nU).1
    obtain ⟨Y',ys,ya⟩ := hod_paired_finite_words Z (p := p) hw (fg.bound_l mV).1
    have xeq := Z.1.eq_of_same_members X X'.val (fun a => (sX a).trans (xa a).symm)
    have yeq := Z.1.eq_of_same_members Y Y'.val (fun a => (sY a).trans (ya a).symm)
    subst X Y
    refine ⟨X',Y',xs,ys,fun D DX => ?_⟩
    obtain ⟨E,law,asOuter⟩ := prefix_absolute Z (Y := Y') (D := D)
    obtain ⟨F,hf,uv⟩ := push D.val ((sub_iff Z).mp DX)
    have eq := Z.1.eq_of_same_members F E.val (fun a => (hf a).trans (asOuter a).symm)
    subst F
    exact ⟨E,law,((ut D.val).trans ⟨And.left,fun h => ⟨h,D.property⟩⟩).trans
      (uv.trans ((vt E.val).trans ⟨And.left,fun h => ⟨h,E.property⟩⟩).symm)⟩
  · intro n U nU
    obtain ⟨u,nu,ut⟩ := (row n U).mp nU
    obtain ⟨X,sX,ul,cp⟩ := measures n.val u nu
    obtain ⟨Y,sY,ya⟩ := hod_paired_finite_words Z (p := p) hw (fg.bound_l nU).1
    have eq := Z.1.eq_of_same_members X Y.val (fun a => (sX a).trans (ya a).symm)
    subst X
    have odu := od_of_hod_measure_row Z od n.property fn nu
    obtain ⟨V,vt,m,c⟩ := hod_complete_ultrafilter_trace Z odu ul cp
    have same : U = V := Subtype.ext (Z.1.eq_of_same_members U.val V.val
      (fun x => (ut x).trans (vt x).symm))
    subst V
    exact ⟨Y,sY,m,c⟩

#print axioms hod_coherent_measure_tower_trace
end UltimateL.Intro.RankMarker
