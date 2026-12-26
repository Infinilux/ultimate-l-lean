import UltimateL_WoodinGHColumnTrace
import UltimateL_WoodinHCMeasureCode

/-! Read the column predicate directly on the graph of real names.
The negative systems are needed only for this test at HOD real parameters.
Neither the ambient collapse map nor its range occurs in the predicate. -/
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

noncomputable def ghHodIncl : FullMap H M :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a y =>
    ⟨fun h => ⟨⟨y,hod_transitive_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

def GhNegativeSystems (d : RankCut W) (w : H.Domain) (code : M.Domain → Prop) : Prop :=
  ∀ τ μ, H.IsOrdinal τ → H.IsOrdinal μ → H.mem τ d.α → H.mem μ d.α →
    ∃ k : H.Domain, H.IsOrdinal k ∧ H.mem w k ∧ H.mem τ k ∧ H.mem μ k ∧
      ∃ p indices Q S T D F : M.Domain, M.IsOrdinal p ∧
        Fseq_space_d J w.val w.val indices ∧ M.IsCartesianProduct J Q w.val p ∧
        Fseq_space_d J w.val Q S ∧ Tree_d S T ∧ Od_d T ∧ Od_d F ∧ Fn0_d indices D F ∧
        (∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U F →
          ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d k.val X U) ∧
        StrongPrefixHomogeneity Z w.val p Q S T F ∧
        (∀ x, Fn0_d w.val w.val x →
          (Tp_projection_d J w.val w.val Q S T x ↔ ¬ code x))

def GhColumnQuery (ω R P b x : M.Domain) : Prop :=
  ∃ T h C i a, M.TransitiveSet T ∧ Kh_counted_d ω h ∧
    GhCountedChart Z ω R P T h C ∧ Rd_entry_d i x h ∧ Rd_entry_d i a C ∧ Rd_entry_d a b P

theorem gh_column_query_iff {ω R P b x A Y F : M.Domain}
    (real : Baire_d J ω R) (choice : Rcc_d J ω R) (all : M.MemberSubset R Y)
    (wf : Wc_map_d R P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y))
    (ba : Rd_entry_d b A F) (xr : M.mem x R) :
    GhColumnQuery Z ω R P b x ↔ M.mem x A := by
  constructor
  · rintro ⟨T,h,C,i,a,tr,_,chart,ix,ia,ab⟩
    obtain ⟨y,_,ay⟩ := wf.function.2.1 a (chart.names.output_mem_of_pairMember ia)
    obtain rfl := gh_counted_chart_fixed Z tr chart wf (gh_forward_congr Z wf edge) ix ia ay
    exact (edge _ _ _ _ ay ba).mp ab
  · intro hit
    obtain ⟨T,h,tc,fn,onto,small⟩ := gh_real_tc_enumeration Z real xr
    obtain ⟨i,iw,ix⟩ := onto x tc.2.1
    obtain ⟨C,chart,read⟩ := gh_counted_chart_in_source Z choice tc.1
      (tc.2.2 Y wf.transitive (all _ xr)) fn onto wf edge
    obtain ⟨a,_,ia⟩ := chart.names.2.2 i iw
    exact ⟨T,h,C,i,a,tc.1,small,chart,ix,ia,(edge _ _ _ _ (read i x a ix ia) ba).mpr hit⟩

set_option maxHeartbeats 650000 in
theorem gh_column_ub (d : RankCut W) (k : (d.model W).Models ZFC)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f)
    {p : GhNameQueryData W} {q : GhNameQueryData Z} (c : GhHcComparison p q (ghHodIncl Z))
    (wD : H.mem p.ω d.X)
    (counted : ∀ a, Kh_counted_d p.ω a → p.HC a)
    (idx : Kc_index_d I p.ω p.f p.g) (choice : Rcc_d J q.ω q.R)
    {Y F : M.Domain} {U G B : H.Domain} (all : M.MemberSubset q.R Y)
    (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b q.P ↔ M.mem x y))
    (low : Wc_map_d p.R p.P U G) (bu : H.mem B U) (sub : H.MemberSubset B p.R)
    (systems : ∀ b, H.mem b p.R → GhNegativeSystems Z d p.ω (GhColumnQuery Z q.ω q.R q.P b.val)) :
    LocalUBAt W d p.ω p.R B := by
  obtain ⟨b,A,br,_,ba,trace⟩ := gh_column_trace Z c counted idx choice all wf edge low bu sub
  obtain ⟨D,_,read,_,_,ub⟩ := hod_hc_code_of_negative_systems Z d k wD p.real count _ (systems b br)
  have eq : B = D := W.1.eq_of_same_members _ _ (fun x => by
    rw [trace,read]
    apply and_congr_right
    intro xr
    let e := ghHodIncl Z
    exact (gh_column_query_iff Z q.real choice all wf edge ba
      (real_image Z e.inj e.full W p.real q.real xr)).symm)
  exact eq.symm ▸ ub

#print axioms gh_column_query_iff
#print axioms gh_column_ub
end UltimateL.Intro.RankMarker
