import UltimateL_WoodinGHSlidingJoin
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
variable {I α ζ V θ ν ξ : M.Domain}

include Z in
set_option maxHeartbeats 1180000 in
/-- Obtain an actual successful code whose restriction to every
fixed coordinate class agrees with a real set from U. No common bound
is required, and the original x, f and g have not changed. -/
theorem gh_sliding_recode
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (xr : M.mem x R)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R) (up : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (all : M.MemberSubset R H) (names : GhSlideNames Z w R U H Q)
    (tt : M.TransitiveSet T) (collapse : Mc_iso_d H T L)
    (fix : ∀ y, M.mem y R → Rd_entry_d y y L)
    (st : M.mem S T) (good : GhReadyAt (M:=M) S T st)
    (root : GhNativeRootDecoder (M:=M) T x decode) :
    ∃ E z, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧ M.mem z w ∧
      ∀ n, M.mem n w → ∃ Y, M.mem Y U ∧ M.MemberSubset Y R ∧
        ∀ c, M.mem c R → Rd_entry_d z n c → (M.mem c E ↔ M.mem c Y) := by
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
  have tu := ja_transitive_l S P₀ seed.transitive up.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z up tu su ready
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have literal : GhLiteralAnchors (M:=M) w R f g D := by
    intro y a yr ya
    have ay := mark y a yr ya
    exact (defn a y).mpr ⟨gf.input_mem_of_pairMember ay,y,ay,fix y yr⟩
  exact ⟨E,z,er,gh_trace_of_native_decoder_data Z real dc idx xr er decode decode_closed
    ⟨P,T,D,A,S,wc,read,de,literal,ar,seed,⟨st,good⟩,root⟩,zw,
    fun _ nw => gh_sliding_patch Z real idx zw lim seed.transitive up (tu S su R rs)
      all names chart gf read ge nw⟩


include Z in
set_option maxHeartbeats 680000 in
/-- A uniform signed minimum is in fact unsigned least among *all*
real sets omitted by U, both for an outsider and for its dual. -/
theorem gh_sliding_exact
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (finite : Fseq_space_d J w w I)
    (seed : Seed (M:=M) A R S) (tu : M.TransitiveSet U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (er : M.MemberSubset E R)
    (least : ∀ D, M.MemberSubset D R → GhFixedGoal (M:=M) x f g D R → GhSignedReducible Z R I E D)
    (dr : M.MemberSubset D R) (hit : GhFixedGoal (M:=M) x f g D R) (zw : M.mem z w)
    (patch : ∀ n, M.mem n w → ∃ Y, M.mem Y U ∧ M.MemberSubset Y R ∧
      ∀ c, M.mem c R → Rd_entry_d z n c → (M.mem c D ↔ M.mem c Y))
    (br : M.MemberSubset B R) (out : ¬ M.mem B U) :
    Reduces (M:=M) w R E B ∧ FlipReduces (M:=M) w R E B := by
  have below X (xr : M.MemberSubset X R) (miss : ¬ M.mem X U) : Reduces (M:=M) w R D X := by
    apply gh_sliding_join Z real dc zw
    intro n nw
    obtain ⟨Y,yu,yr,ok⟩ := patch n nw
    have strict := gh_wadge_strict_of_not_reverse Z real finite
      (unary_wadge_semilinearity_of_ad Z real ad) yr xr
      (fun le => miss (gh_ready_under_signed_map Z real finite seed tu su ready yu xr le))
    obtain ⟨h,m,r⟩ := strict.1
    exact ⟨h,m,fun c cr y yr cy zn => (ok c cr zn).trans (r c cr y yr cy)⟩
  have pos := below B br out
  have neg : FlipReduces (M:=M) w R D B := by
    obtain ⟨C,cmp⟩ := cm_exists_l K R B
    have cr : M.MemberSubset C R := fun y h => ((cmp y).mp h).1
    have dual y (yr : M.mem y R) := (cmp y).trans (and_iff_right yr)
    have no : ¬ M.mem C U := by
      intro cu
      apply out
      apply gh_ready_under_signed_map Z real finite seed tu su ready cu br
      apply (gh_signed_iff_either_reduces Z real finite br).mpr
      obtain ⟨h,m,r⟩ := reduces_refl Z real (A:=B)
      exact .inr ⟨h,m,fun c cr y yr cy => (r c cr y yr cy).trans
        (Classical.not_not.symm.trans (not_congr (dual y yr).symm))⟩
    obtain ⟨h,m,r⟩ := below C cr no
    exact ⟨h,m,fun c cr y yr cy => (r c cr y yr cy).trans (dual y yr)⟩
  rcases (gh_signed_iff_either_reduces Z real finite er).mp (least D dr hit) with p|n
  · exact ⟨reduces_trans Z real p pos,reduces_trans_flip Z real p neg⟩
  · exact ⟨flip_trans_flip Z real n neg,flip_trans_reduces Z real n pos⟩

#print axioms gh_sliding_recode
#print axioms gh_sliding_exact
end UltimateL.Intro.RankMarker
