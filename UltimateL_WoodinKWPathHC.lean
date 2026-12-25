import UltimateL_WoodinKWPathReals
import UltimateL_WoodinRStarHartogs
import UltimateL_WoodinGHCanonicalTest

/-! Every old hereditarily countable object, including its countability,
is eventually seen in the actual ground HODs of representatives. Extra
parameters such as a finite old history are allowed; the full exterior
HOD has not been substituted for these inner models. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
set_option maxHeartbeats 2600000
open LargeCardinal Pmax UltimateL.Intro.WeakCollapse.ProductLevy
variable {R Y : M.Domain} (real : Baire_d J w R)

noncomputable def ghKWHODMap (q : M.Domain) : FullMap (hb_model_l Z q) M :=
  ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun b y =>
    ⟨fun h => ⟨⟨y,ha_trans_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

include real in
theorem gh_kw_hod_hc_code {a : M.Domain} (hc : Kh_counted_d w a) :
    ∃ b, M.mem b R ∧ ∀ q : M.Domain, Hb_d q b →
      let L := hb_model_l Z q
      ∃ v y : L.Domain, L.IsOmega v ∧ Kh_counted_d v y ∧ y.val = a := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨o,no,ow⟩ := real.1.1.1
  obtain ⟨X,F,cover⟩ := hc
  obtain ⟨b,D,T,bf,coded⟩ := kc_object_encode_l Z real.1 ow idx cover
  refine ⟨b,(real.2 _).mpr (fn0_function_l K bf.1),fun q h => ?_⟩
  let L := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let i := ghKWHODMap Z q
  obtain ⟨v,vo⟩ := ZF.exists_omega W
  obtain ⟨r,s,pair⟩ := kc_index_exists_l W vo
  have eq := (image_omega_kp_l i.map i.inj i.full W K vo).eq_l Z.1 real.1
  have check := pair.image_l W Z i.map i.inj i.full vo
  rw [eq] at check
  obtain ⟨ir,is'⟩ := gh_index_unique Z check idx
  let z : L.Domain := ⟨b,h⟩
  have fn : Fn0_d v v z := by
    apply (rq_fn_image_l W Z i.map i.inj i.full v v z).mpr
    rw [eq]
    exact bf.1
  have up : Kc_iso_d (i.map v) o (i.map r) (i.map s) (i.map z) D X T a := by
    rw [eq,ir,is']
    exact coded
  obtain ⟨y,small,ya⟩ := hc_return_of_single_root_code W Z i vo
    (ZFC.dc_l (kp_pair_l (ZF.modelsKP W)) (hb_model_zfc_l Z q) vo) pair fn no up
  exact ⟨v,y,vo,small,ya⟩

variable {G : M.Domain → Prop} (gen : Generic_d M P O P G)
    (dom : GhKWDegrees Y R D) (cones : GhKWMartin Y R D U)
include f gen real dom cones in
theorem gh_kw_path_all_hc {a : M.Domain} (hc : Kh_counted_d w a) :
    ∃ n, M.mem n w ∧ ∀ i d, GhKWPathRow (M:=M) G i d → ¬ M.mem i n →
      (∃ x, M.mem x d) ∧ ∀ x, M.mem x d → ∀ q, Ob_d q Y → Ob_d q x →
        let L := hb_model_l Z q
        ∃ v y : L.Domain, L.IsOmega v ∧ Kh_counted_d v y ∧ y.val = a := by
  obtain ⟨b,br,go⟩ := gh_kw_hod_hc_code Z real hc
  obtain ⟨n,nw,tail⟩ := gh_kw_path_reals Z f gen real dom cones br
  refine ⟨n,nw,fun i d row ni => ?_⟩
  obtain ⟨ne,all⟩ := tail _ _ row ni
  refine ⟨ne,fun x xd q yq xq => ?_⟩
  obtain ⟨p,pr⟩ := J.total Y x
  exact go q (gh_kw_hod_mono Z (ob_pair_l Z q yq xq pr) b (all x xd p pr))

#print axioms gh_kw_hod_hc_code
#print axioms gh_kw_path_all_hc
end UltimateL.Intro.RankMarker
