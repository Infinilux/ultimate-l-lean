import UltimateL_WoodinGHSlidingEdges
import UltimateL_WoodinGHLocalMarkedChart
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

include Z in
set_option maxHeartbeats 1150000 in
/-- The actual collapse can be made outside U. Once its old charts have
the countable upper-bound property, its exact fixed-test edge graph
belongs to U. No external countability or well-foundedness is needed. -/
theorem gh_sliding_test
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (xr : M.mem x R)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R) (up : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (all : M.MemberSubset R H) (names : GhSlideNames Z w R U H Q)
    (bound : GhSlideBound Z w R U)
    (tt : M.TransitiveSet T) (collapse : Mc_iso_d H T L)
    (fix : ∀ y, M.mem y R → Rd_entry_d y y L)
    (st : M.mem S T) (good : GhReadyAt (M:=M) S T st)
    (root : GhNativeRootDecoder (M:=M) T x decode) :
    ∃ E, M.mem E U ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨G,gf,go,mark,chart⟩ := gh_sliding_marked Z real idx zw all names
  have cmp := collapse.bijection_l K
  obtainₛ D,df,defn := ⟪L ∘ G⟫ via gf,cmp.1.1
  have onto : M.IsSetSurjectiveOnto J D R T := by
    intro y yt
    obtain ⟨s,sh,sy⟩ := cmp.2 y yt
    obtain ⟨a,aq,az⟩ := go s sh
    exact ⟨a,aq,(defn a y).mpr ⟨aq,s,az,sy⟩⟩
  obtain ⟨E,P,er,_,read,de,wc⟩ := gh_forward_code Z real idx tt df onto
  have ge a b y t (ay : Rd_entry_d a y G) (bt : Rd_entry_d b t G) :
      Rd_entry_d a b P ↔ M.mem y t := by
    obtain ⟨u,_,yu⟩ := cmp.1.1.2.2 y (gf.output_mem_of_pairMember ay)
    obtain ⟨v,_,tv⟩ := cmp.1.1.2.2 t (gf.output_mem_of_pairMember bt)
    have au := (defn a u).mpr ⟨gf.input_mem_of_pairMember ay,y,ay,yu⟩
    have bv := (defn b v).mpr ⟨gf.input_mem_of_pairMember bt,t,bt,tv⟩
    exact (de a b u v au bv).trans (collapse.member y t u v yu tv).symm
  have eu := gh_sliding_edges Z real idx dc zw seed up su ready all names bound chart gf er read ge
  have literal : GhLiteralAnchors (M:=M) w R f g D := by
    intro y a yr ya
    have ay := mark y a yr ya
    exact (defn a y).mpr ⟨gf.input_mem_of_pairMember ay,y,ay,fix y yr⟩
  exact ⟨E,eu,er,gh_trace_of_native_decoder_data Z real dc idx xr er decode decode_closed
    ⟨P,T,D,A,S,wc,read,de,literal,ar,seed,⟨st,good⟩,root⟩⟩

#print axioms gh_sliding_test
end UltimateL.Intro.RankMarker
