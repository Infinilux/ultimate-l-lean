import UltimateL_WoodinGHProfileClasses

/-! Form the graph of the unique large classes in HOD before
applying completeness. Individual witnesses alone would not suffice. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

open InnerModel.Relative

theorem gh_hod_graph {D C : H.Domain} {B f : M.Domain}
    (fn : Fn0_d D.val B f) (od : Od_d f)
    (range : ∀ i y, Rd_entry_d i y f → M.mem y C.val) :
    ∃ g : H.Domain, g.val = f ∧ Fn0_d D C g := by
  let e := ghHodIncl Z
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct W I D C
  have up := image_product_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full prod
  obtain ⟨V,tr,pv,vo⟩ := P.property
  have fh : Hod_d f := by
    apply hod_bounded_l K tr vo od
    intro p pf
    obtain ⟨i,id,y,_,pair⟩ := fn.1 p pf
    exact tr _ pv p ((up p).mpr ⟨i,id,y,range i y ⟨p,pair,pf⟩,pair⟩)
  let g : H.Domain := ⟨f,fh⟩
  let ρ : Env H 3 := ⟨fun i => [D,C,g].get i,fun _ => g⟩
  have eq : Fn0_d D C g ↔ Fn0_d D.val C.val f :=
    (fn0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e.map e.inj e.full (fn0_delta_l ..) ρ).trans
      (fn0_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)))
  refine ⟨g,rfl,eq.mpr ⟨?_,?_,fun i _ y _ z _ => (fn0_function_l K fn).1.2 i y z⟩⟩
  · intro p pf
    obtain ⟨i,id,y,_,pair⟩ := fn.1 p pf
    exact ⟨i,id,y,range i y ⟨p,pair,pf⟩,pair⟩
  · intro i id
    obtain ⟨y,_,iy⟩ := fn.2.1 i id
    exact ⟨y,range i y iy,iy⟩

variable {κ U θ μ : H.Domain} {q l R Y A V V' : M.Domain}
  (ord : H.IsOrdinal κ) (ultra : Maximal_d (ℳ := H) κ U) (cc : Ed_complete_d κ κ U)
  (th : Theta J R θ.val) (tk : H.mem θ κ)
  {b : Basis M} (basis : b.Valid Z R) (od : GhODB b)
  (minimum : GhDegreeMinimum Z R b.T) (yo : Od_d Y) (ay : M.mem A Y)
  (cover : ∀ B C, M.mem B Y → M.mem C Y → GhSignedReducible Z R b.T B C)


set_option maxHeartbeats 1200000 in
include ord ultra cc th tk basis od minimum yo ay cover in
theorem gh_common_profile (oq : M.IsOrdinal q) (mk : H.mem μ κ) :
    ∃ D : H.Domain, H.mem D U ∧ ∀ i j, M.mem i D.val → M.mem j D.val →
      ∀ l, M.mem l μ.val → GhProfileAgree Z q l Y R i j := by
  let e := ghHodIncl Z
  have ok := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a := κ)).mp ord
  have om := ok.mem (show M.mem μ.val κ.val from mk)
  let φ : BinarySchema 5 := ⟨closedₛ ghProfileClass_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [q,Y,R,κ.val,U.val].get i,fun _ => q⟩
  have sat m V : φ.denote ρ m V ↔ GhProfileClass Z q Y R κ.val U.val m V := by
    simp only [schema_read,φ,ghProfileClass_sat_l Z]
    rfl
  obtain ⟨B,f,fn,fo,law⟩ := gh_table Z φ basis.reals.1 ρ _ sat (od_ordinal_l Z om)
    (Fin.cases (od_ordinal_l Z oq) (Fin.cases yo (Fin.cases (gh_baire_od Z basis.reals)
      (Fin.cases (hod_od_l κ.property) (Fin.cases (hod_od_l U.property) (fun i => i.elim0))))))
    (fun m mm => gh_profile_exists Z ord ultra cc th tk basis od minimum yo ay cover oq (om.mem mm))
    (fun _ _ _ _ h k => gh_profile_unique Z ultra h k)
  obtain ⟨g,eg,gf⟩ := gh_hod_graph Z (D := μ) (C := U) fn fo (fun m V h => ((law m V).mp h).2.1)
  subst f
  obtain ⟨D,du,inter⟩ := cc μ mk g gf
  refine ⟨D,du,?_⟩
  intro i j id jd l lm
  obtain ⟨a,ad,rfl⟩ := (e.full D i).mp id
  obtain ⟨c,cd,rfl⟩ := (e.full D j).mp jd
  obtain ⟨m,mm,rfl⟩ := (e.full μ l).mp lm
  obtain ⟨V,vu,mv⟩ := gf.2.1 m mm
  have hit := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 m V g).mp mv
  obtain ⟨_,_,x,_,vx⟩ := (law m.val V.val).mp hit
  have ha := ((vx a.val).mp (((inter a).mp ad).2 m mm V vu mv)).2
  have hc := ((vx c.val).mp (((inter c).mp cd).2 m mm V vu mv)).2
  exact fun B y r t => (ha B y r t).symm.trans (hc B y r t)

#print axioms gh_hod_graph
#print axioms gh_common_profile
end UltimateL.Intro.RankMarker
