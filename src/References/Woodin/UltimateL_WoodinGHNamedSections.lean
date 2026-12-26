import UltimateL_WoodinGHSelectedCode

/-! Read a real coding an HC witness directly. The predicate can be
compiled using DC, but this direction only needs the ZFC of HOD. The
trees use a single fixed pair of coding functions and the old HC
parameters, and are needed only for nonempty sections. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhNamedSection (ω z f g R E : M.Domain) {n : Nat} (φ : Kh_form_m (n+1))
    (v : Fin n → M.Domain) (b : M.Domain) : Prop :=
  M.mem b R ∧ ∃ x, Kh_name_d ω z f g b x ∧
    Kh_truth_d E (Kh_counted_d ω) φ (Fin.cases x v)

def GhNamedTrees (w z f g : H.Domain) (R E : M.Domain) : Prop :=
  ∀ {n : Nat} (φ : Kh_form_m (n+1)) (v : Fin n → H.Domain),
    (∀ i, Kh_counted_d w (v i)) →
    let query := GhNamedSection (M := M) w.val z.val f.val g.val R E φ (Subtype.val ∘ v)
    (∃ b, query b) →
    ∃ κ P G T : M.Domain, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w.val κ ∧
      Fseq_space_d J w.val P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ b, Tp_projection_d J w.val w.val P G T b ↔ query b

theorem gh_hod_decode_name {w z f g r : H.Domain} {R b x : M.Domain}
    (low : Baire_d I w r) (real : Baire_d J w.val R)
    (hz : ∀ a, ¬ H.mem a z) (zw : H.mem z w) (idx : Kc_index_d I w f g)
    (od : Hod_d b) (br : M.mem b R) (name : Kh_name_d w.val z.val f.val g.val b x) :
    HodHC Z w x := by
  let e := ghHodIncl Z
  let a : H.Domain := ⟨b,od⟩
  have re (t) : M.mem t R ↔ Fn0_d w.val w.val t :=
    (real.2 t).trans ⟨fn0_of_function_l (ZF.modelsKP Z),fn0_function_l (ZF.modelsKP Z)⟩
  have lr (t) : H.mem t r ↔ Fn0_d w w t :=
    (low.2 t).trans ⟨fn0_of_function_l (ZF.modelsKP W),fn0_function_l (ZF.modelsKP W)⟩
  have zi : ∀ t, ¬ M.mem t z.val := fun t h => ((e.full z t).mp h).elim (fun u hu => hz u hu.1)
  have idx' := idx.image_l W Z e.map e.inj e.full low.1
  obtain ⟨D,T,F,cert⟩ := name
  have valid := cert.valid_l Z (A := R) real.1 zi zw re idx' ((re b).mp br)
  have loc := hc_code_valid_down e (F := f) (G := g) (b := a) (r := r)
    (fun t ht => real_image Z e.inj e.full W low real ht) valid
  have ar := (lr a).mpr ((rq_fn_image_l W Z e.map e.inj e.full w w a).mpr ((re b).mp br))
  obtain ⟨y,yh,⟨_,_,_,yn⟩⟩ := kc_valid_name_l W low.1 (ZFC.dc_l I (hod_zfc Z) low.1)
    hz zw lr idx ar loc
  have move := yn.image_l W Z e.map e.inj e.full
  have refl := (kc_eq_truth_l Z real.1 idx' zi zw (A := R) (fun t => (re t).mpr) cert cert).mpr rfl
  exact ⟨y,(kc_eq_truth_l Z real.1 idx' zi zw (A := R) (fun t => (re t).mpr) move cert).mp refl,yh⟩

set_option maxHeartbeats 700000 in
theorem gh_named_hc_truth {w z f g r : H.Domain} {R E : M.Domain}
    (low : Baire_d I w r) (real : Baire_d J w.val R)
    (hz : ∀ a, ¬ H.mem a z) (zw : H.mem z w) (idx : Kc_index_d I w f g)
    (od : Od_d E) (trees : GhNamedTrees Z w z f g R E) :
    ∃ D : H.Domain, ∀ {n} (φ : Kh_form_m n) (v : Fin n → H.Domain),
      (∀ i, Kh_counted_d w (v i)) → (Kh_truth_d D (Kh_counted_d w) φ v ↔
        Kh_truth_d E (Kh_counted_d w.val) φ (Subtype.val ∘ v)) := by
  let e := ghHodIncl Z
  obtain ⟨D,read⟩ := hod_measure_trace Z od
  have incl (a) (ha : HodHC Z w a) : Kh_counted_d w.val a := by
    obtain ⟨y,rfl,U,h,c⟩ := ha
    let ρ : Env H 4 := ⟨fun i => [w,U,h,y].get i,fun _ => w⟩
    refine ⟨U.val,h.val,?_⟩
    exact (kc_cover_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e.map e.inj e.full (kc_cover_delta_l ..) ρ).mp
        ((kc_cover_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr c))
  have trace (a) (ha : HodHC Z w a) : M.mem a D.val ↔ M.mem a E := by
    obtain ⟨y,rfl,_⟩ := ha
    exact (read y.val).trans (and_iff_left y.property)
  refine ⟨D,?_⟩
  intro n φ v hv
  apply (gh_hod_hc_image Z w D φ v).trans
  refine kh_truth_restrict_l incl trace ?_ φ _ (fun i => ⟨v i,rfl,hv i⟩)
  rintro k ψ xs hs ⟨x,⟨U,h,c⟩,pass⟩
  obtain ⟨ys,hys⟩ := Classical.axiomOfChoice hs
  have eq : Subtype.val ∘ ys = xs := funext (fun i => (hys i).1)
  subst xs
  obtain ⟨a,A,F,ar,cert⟩ := kc_object_encode_l Z real.1 (z := z.val) zw
    (idx.image_l W Z e.map e.inj e.full low.1) c
  obtain ⟨κ,P,G,T,ok,prod,space,tr,ot,proj⟩ := trees ψ ys (fun i => (hys i).2)
    ⟨a,(real.2 a).mpr (fn0_function_l (ZF.modelsKP Z) ar.1),x,⟨A,U,F,cert⟩,pass⟩
  obtain ⟨b,bh,bp⟩ := hod_witness_of_od_tree Z real.1 ok prod space tr ot
    ⟨a,(proj a).mpr ⟨(real.2 a).mpr (fn0_function_l (ZF.modelsKP Z) ar.1),x,⟨A,U,F,cert⟩,pass⟩⟩
  obtain ⟨br,t,tn,good⟩ := (proj b).mp bp
  exact ⟨t,gh_hod_decode_name Z low real hz zw idx bh br tn,good⟩

#print axioms gh_hod_decode_name
#print axioms gh_named_hc_truth
end UltimateL.Intro.RankMarker
