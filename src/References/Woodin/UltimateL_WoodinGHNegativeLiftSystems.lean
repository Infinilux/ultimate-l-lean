import UltimateL_WoodinGHFullBranchLift
import UltimateL_WoodinGHCodedPresentation

/-! A branch-local lift and unlifted coded finite rows suffice for
the literal negative-system interface. The tower's three structural
properties are derived; none is supplied as an input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)

include Z in
theorem gh_normalized_prefix_tower {w A C F x : M.Domain}
    (hw : M.IsOmega w) (indices : Fseq_space_d J w w A) (tab : Fn0_d A C F)
    (xf : Fn0_d w w x) :
    ∃ N, Fn0_d w C N ∧ ∀ n U, Rd_entry_d n U N ↔ M.mem n w ∧ PrefixMeasureRow_d w x F n U := by
  let f := fn0_function_l K xf
  obtainₛ (point) N,nf,read := ⟪n ∈ w ↦ U ∈ C | PrefixMeasureRow_d(w,x,F,n,U)⟫ using J
  case value =>
    intro n nw
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z hw f nw
    have sx := (ds_restrict_iff_l J sf f.1).mp cut
    obtain ⟨U,uC,sU⟩ := tab.2.1 s ((indices s).mpr ⟨n,nw,sf⟩)
    refine ⟨U,uC,⟨s,fn0_of_function_l K sf,sx,sU⟩,?_⟩
    rintro V ⟨t,tf,tx,tV⟩
    have eq := cut.eq Z.1 ((ds_restrict_iff_l J (fn0_function_l K tf) f.1).mpr tx)
    subst t
    exact (fn0_function_l K tab).1.2 _ _ _ sU tV
  exact ⟨N,fn0_of_function_l K nf,read⟩

set_option maxHeartbeats 550000 in
include Z in
theorem gh_strong_homogeneity_of_full_lifts {w p Q G T A C F κ : M.Domain}
    (hw : M.IsOmega w) (wk : M.mem w κ)
    (indices : Fseq_space_d J w w A) (tab : Fn0_d A C F) (space : Fseq_space_d J w Q G)
    (ultraRows : ∀ s n U, M.mem n w → Fn0_d n w s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U)
    (full : ∀ x, Fn0_d w w x → Tp_projection_d J w w Q G T x →
      ∀ N, Fn0_d w C N →
        (∀ n U, Rd_entry_d n U N ↔ M.mem n w ∧ PrefixMeasureRow_d w x F n U) →
        Nonempty (GhFullBranchLift w p Q G T x N κ)) :
    StrongPrefixHomogeneity Z w p Q G T F := by
  intro x xf xp N read
  obtain ⟨L,lf,lr⟩ := gh_normalized_prefix_tower Z hw indices tab xf
  obtain ⟨lift⟩ := full x xf xp L lf lr
  have liftN : GhFullTowerLift w p N κ := {
    Y := lift.Y
    V := lift.V
    words := lift.words
    ultra := lift.ultra
    complete := lift.complete
    projection := fun n U nU => lift.projection n U ((lr n U).mpr ((read n U).mp nU)) }
  have nsmall : ∀ n U, Rd_entry_d n U N → M.MemberSubset n w :=
    fun n U nU => (hw.isOrdinal K).transitive n ((read n U).mp nU).1
  have testU (n U : M.Domain) (nU : Rd_entry_d n U N) :
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U := by
    obtain ⟨nw,s,sf,_,su⟩ := (read n U).mp nU
    exact ultraRows s n U nw sf su
  refine ⟨gh_full_measure_gives_coherence Z nsmall liftN,?_,
    gh_full_measure_gives_joint_thread Z wk liftN testU⟩
  intro n nw
  obtain ⟨E,U,X,s,nU,eU,xx,sf,sx,tag⟩ := gh_full_measure_gives_sections Z hw xf space lf lift n nw
  exact ⟨E,U,X,s,(read n U).mpr ((lr n U).mp nU),eU,xx,sf,sx,tag⟩

variable {K₀ : Structure.{0}} (k : K₀.Models KP) (e : FullMap K₀ M)

/-- Input at one weak-partition budget. The finite measures are still
coded in the one transitive source, and above individual projecting
reals a single full witness measure gives the finite restrictions.
The projected sign is for the literal external query. -/
structure GhCodedFullNegative (w κ : H.Domain) (query : M.Domain → Prop) where
  p : M.Domain
  indices : M.Domain
  Q : M.Domain
  G : M.Domain
  T : M.Domain
  C : M.Domain
  F : M.Domain
  realCodes : K₀.Domain
  bound : K₀.Domain
  universal : K₀.Domain
  norm : K₀.Domain
  ordinal : M.IsOrdinal p
  words : Fseq_space_d J w.val w.val indices
  pair : M.IsCartesianProduct J Q w.val p
  space : Fseq_space_d J w.val Q G
  tree : Tree_d G T
  odT : Od_d T
  odF : Od_d F
  table : Fn0_d indices C F
  coding : GHBoundedCoding e realCodes bound universal norm
  rows : ∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U F →
    Nonempty (GHCodedMeasureRow k e p n U κ.val bound)
  full : ∀ x, Fn0_d w.val w.val x → Tp_projection_d J w.val w.val Q G T x →
    ∀ N, Fn0_d w.val C N →
      (∀ n U, Rd_entry_d n U N ↔ M.mem n w.val ∧ PrefixMeasureRow_d w.val x F n U) →
      Nonempty (GhFullBranchLift w.val p Q G T x N κ.val)
  sign : ∀ x, Fn0_d w.val w.val x → (Tp_projection_d J w.val w.val Q G T x ↔ ¬ query x)

set_option maxHeartbeats 450000 in
/-- Build the actual negative systems from a cofinal supply of the
different, branch-local measure certificate. Neither the finite
measure axioms in the outer model nor strong homogeneity are inputs.
This also applies to nonclosed sections and to nonprincipal rows. -/
theorem gh_negative_systems_of_coded_full_lifts (d : RankCut W) {w : H.Domain}
    (hw : H.IsOmega w) {query : M.Domain → Prop}
    (cofinal : ∀ τ μ, H.IsOrdinal τ → H.IsOrdinal μ → H.mem τ d.α → H.mem μ d.α →
      ∃ κ, H.IsOrdinal κ ∧ H.mem w κ ∧ H.mem τ κ ∧ H.mem μ κ ∧
        Nonempty (GhCodedFullNegative Z k e w κ query)) :
    GhNegativeSystems Z d w query := by
  let j := ghHodIncl Z
  have ho := image_omega_kp_l j.map j.inj j.full W K hw
  intro τ μ ot om tα mα
  obtain ⟨κ,ok,wk,tk,mk,⟨data⟩⟩ := cofinal τ μ ot om tα mα
  have rows (s n U : M.Domain) (nw : M.mem n w.val) (fs : Fn0_d n w.val s) (entry : Rd_entry_d s U data.F) :
      ∃ X, Rq_words_d n data.p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ.val X U := by
    obtain ⟨row⟩ := data.rows s n U nw fs entry
    exact row.ambient Z k e data.coding
  have hom := gh_strong_homogeneity_of_full_lifts Z ho (show M.mem w.val κ.val from wk)
    data.words data.table data.space (fun s n U nw fs su => by
      obtain ⟨X,words,ultra,_⟩ := rows s n U nw fs su
      exact ⟨X,words,ultra⟩) data.full
  exact ⟨κ,ok,wk,tk,mk,data.p,data.indices,data.Q,data.G,data.T,data.C,data.F,
    data.ordinal,data.words,data.pair,data.space,data.tree,data.odT,data.odF,data.table,rows,hom,data.sign⟩

#print axioms gh_normalized_prefix_tower
#print axioms gh_strong_homogeneity_of_full_lifts
#print axioms gh_negative_systems_of_coded_full_lifts
end UltimateL.Intro.RankMarker
