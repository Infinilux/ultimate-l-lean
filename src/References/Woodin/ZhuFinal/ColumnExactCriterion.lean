import ColumnPositiveConverse
import ColumnActualTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {N : Structure.{0}} (W : N.Models ZF) (j : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
theorem small_positive_carrier_descends_rcc {w R θ α x f g : N.Domain} {H : M.Domain}
    (real : Baire_d J w R) (same : Baire_d I (j.map w) (j.map R))
    (ad : AD_d I) (choice : Rcc_d I (j.map w) (j.map R))
    (idx : Kc_index_d I (j.map w) (j.map f) (j.map g))
    (th : Theta J R θ) (bounded : N.mem α θ)
    (marked : GhMarkedCapsule (M:=M) H (j.map R) (j.map x) (j.map f) (j.map g))
    (car : PositiveCarrierAt Z (j.map w) (j.map R) (j.map f) (j.map g) H (j.map α)) :
    ∃ E, GhFixedGoal (M:=N) x f g E R ∧ GhTwoSuslin W w R E := by
  obtain ⟨q,pq⟩ := ZF.exists_cartesianProduct W J w α
  obtain ⟨γ,i,gt,_,inj⟩ := gh_packed_letters W pq real th bounded
  have pq' := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) j.map j.inj j.full pq
  have inj' := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) j.map j.inj j.full inj
  have oa := (image_ordinal_kp_iff_l j.map j.inj j.full (ZF.modelsKP W) K).mp (th.1.mem bounded)
  obtain ⟨E,C,er,pass,comp,et,ct⟩ := marked_at_alphabet Z same choice idx oa pq' inj' marked car
  obtain ⟨e,es,rfl,et'⟩ := name_of_small_projected_set Z W j real same ad th gt er et
  obtain ⟨c,_,rfl,ct'⟩ := name_of_small_projected_set Z W j real same ad th gt
      (fun z zc=>(comp z).mp zc |>.1) ct
  have cr : ∀ z, N.mem z c ↔ N.mem z R ∧ ¬ N.mem z e := fun z =>
    j.mem.symm.trans ((comp (j.map z)).trans (and_congr j.mem (not_congr j.mem)))
  refine ⟨e,(fixed_truth_shared Z W j ..).mpr pass,es,c,γ,γ,cr,th.1.mem gt,et',th.1.mem gt,ct'⟩


theorem projected_set_lifts {w R B α : N.Domain}
    (real : Baire_d J w R) (same : Baire_d I (j.map w) (j.map R))
    (ord : N.IsOrdinal α) (pr : GhOrdinaryProjection W w α B) :
    GhOrdinaryProjection Z (j.map w) (j.map α) (j.map B) := by
  obtain ⟨Q,F,T,pq,fs,tr,law⟩ := pr
  have pq' := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) j.map j.inj j.full pq
  have fs' := image_fseq_l W Z j.map j.inj j.full real.1 same.1 fs
  have tr' : Tree_d (j.map F) (j.map T) := by
    refine ⟨(image_subset_iff_l j.map j.inj j.full).mpr tr.1,?_⟩
    intro v vt s sf sv
    obtain ⟨v',vt',rfl⟩ := (j.full T v).mp vt
    obtain ⟨s',sf',rfl⟩ := (j.full F s).mp sf
    exact j.mem.mpr (tr.2 v' vt' s' sf' ((image_subset_iff_l j.map j.inj j.full).mp sv))
  refine ⟨j.map Q,j.map F,j.map T,pq',fs',tr',?_⟩
  intro x xf
  obtain ⟨y,yr,rfl⟩ := (j.full R x).mp ((same.2 x).mpr (fn0_function_l K xf))
  exact (gh_ordinal_tree_projection_absolute W Z j real.1 ord pq fs fs' tr).symm.trans
    ((law y (fn0_of_function_l (ZF.modelsKP W) ((real.2 y).mp yr))).trans j.mem.symm)

theorem fixed_scs_iff_outer_small_capsule {w R θ x f g : N.Domain}
    (real : Baire_d J w R) (same : Baire_d I (j.map w) (j.map R))
    (aN : AD_d J) (dN : Dc_d J w) (aD : AD_d I) (rD : Rcc_d I (j.map w) (j.map R))
    (idx : Kc_index_d J w f g) (th : Theta J R θ) :
    (∃ E, GhFixedGoal (M:=N) x f g E R ∧ GhTwoSuslin W w R E) ↔
    ∃ (α : N.Domain) (H : M.Domain), N.mem α θ ∧
      GhMarkedCapsule (M:=M) H (j.map R) (j.map x) (j.map f) (j.map g) ∧
      PositiveCarrierAt Z (j.map w) (j.map R) (j.map f) (j.map g) H (j.map α) := by
  constructor
  · rintro ⟨E,pass,two⟩
    obtain ⟨H,B,α,low,mark,flat,tree⟩ := genuine_positive_of_fixed_scs W real aN dN idx th pass two
    obtain ⟨T,P,F,hT,wf,ed,br,read⟩ := flat_code_image Z W j real idx flat
    exact ⟨α,j.map H,low,capsule_image Z W j mark,T,P,F,j.map B,hT,wf,ed,br,
      projected_set_lifts Z W j real same (th.1.mem low) tree,read⟩
  · rintro ⟨α,H,low,mark,car⟩
    exact small_positive_carrier_descends_rcc Z W j real same aD rD
      (idx.image_l W Z j.map j.inj j.full real.1) th low mark car
#print axioms projected_set_lifts
#print axioms fixed_scs_iff_outer_small_capsule
end UltimateL.RouteCol
