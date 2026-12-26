import UltimateL_WoodinGHInfinitaryRead
import UltimateL_WoodinGHLarsonLocalGeneric

/-! A genuine ordinal-addressed Boolean input for the Larson code.
A fibre does not have to contain the target set or the ambient reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- Minimal genuine rooted input to the local forcing, before putting
ordinal addresses on its conditions and dense-row indices. The fields
are actual sets of the model and `graph.wf` is its internal WF. -/
structure GhLarsonBooleanSource (w R E δ S T H L F r : M.Domain) : Prop where
  ordinal : M.IsOrdinal δ
  nodes : M.MemberSubset T δ
  words : Fseq_space_d I w w S
  graph : GhLarsonCylinderDiagram Z S T H L F
  root : M.mem r T
  read : ∀ x, M.mem x R → (M.mem x E ↔ GhLarsonNodeSat Z T H L F r x)

include Z W in
theorem gh_larson_wf_pull {T H : N.Domain} (wf : Wf_rel_d (e.map T) (e.map H)) :
    Wf_rel_d T H := by
  intro A sub nz
  obtain ⟨a,aa⟩ := nz
  have sub' : M.MemberSubset (e.map A) (e.map T) :=
    (image_subset_iff_l e.map e.inj e.full).mpr sub
  obtain ⟨b,ba,min⟩ := wf _ sub' ⟨_,e.mem.mpr aa⟩
  obtain ⟨b',bb',rfl⟩ := (e.full A b).mp ba
  refine ⟨b',bb',?_⟩
  intro c ca cb
  exact min _ (e.mem.mpr ca)
    ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 c b' H).mp cb)

theorem gh_larson_node_sat_full_iff {T H L F a x : N.Domain}
    (wf : Wf_rel_d (e.map T) (e.map H)) :
    GhLarsonNodeSat W T H L F a x ↔
      GhLarsonNodeSat Z (e.map T) (e.map H) (e.map L) (e.map F) (e.map a) (e.map x) := by
  refine ⟨?_,?_⟩
  · rintro ⟨V,ev,av⟩
    exact ⟨e.map V,gh_infinitary_eval_up Z W e ev,e.mem.mpr av⟩
  · rintro ⟨V,ev,av⟩
    obtain ⟨U,eu,_⟩ := bsem_exists_unique_l J W (gh_larson_wf_pull Z W e wf) L F x
    obtain ⟨_,_,unique⟩ := bsem_exists_unique_l I Z wf (e.map L) (e.map F) (e.map x)
    have eq : e.map U = V := (unique _ (gh_infinitary_eval_up Z W e eu)).trans (unique _ ev).symm
    exact ⟨U,eu,e.mem.mp (eq.symm ▸ av)⟩

theorem gh_larson_cylinder_pull {S T H L F : N.Domain}
    (g : GhLarsonCylinderDiagram Z (e.map S) (e.map T) (e.map H) (e.map L) (e.map F)) :
    GhLarsonCylinderDiagram W S T H L F := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨gh_larson_wf_pull Z W e g.wf,⟨?_,?_⟩,?_,?_⟩
  · intro p pf
    obtain ⟨a,s,hp⟩ := g.leafFn.1 (e.map p) (e.mem.mpr pf)
    obtain ⟨u,v,pr,_,_⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full hp
    exact ⟨u,v,pr⟩
  · intro a s t as' at'
    exact e.inj (g.leafFn.2 _ _ _ ((entry a s F).mp as') ((entry a t F).mp at'))
  · intro a s as'
    obtain ⟨ss,an⟩ := g.leaf _ _ ((entry a s F).mp as')
    exact ⟨e.mem.mp ss,fun al => an (e.mem.mpr al)⟩
  · intro a al
    obtain ⟨b,bt,ba,only⟩ := g.neg _ (e.mem.mpr al)
    obtain ⟨v,vt,rfl⟩ := (e.full T b).mp bt
    exact ⟨v,vt,(entry v a H).mpr ba,
      fun c ct ca => e.inj (only _ (e.mem.mpr ct) ((entry c a H).mp ca))⟩

/-- Build the fibre inside the smaller model by Separation on that
model's reals. Ambient truth then identifies its image with the
actual original set restricted to those reals. -/
theorem gh_larson_source_fibre {w R₀ δ S T H L F r : N.Domain} {R E : M.Domain}
    (src : GhLarsonBooleanSource Z (e.map w) R E (e.map δ) (e.map S)
      (e.map T) (e.map H) (e.map L) (e.map F) (e.map r))
    (fibre : M.MemberSubset (e.map R₀) R) :
    ∃ X,
      (∀ x, N.mem x X ↔ N.mem x R₀ ∧ GhLarsonNodeSat W T H L F r x) ∧
      ∀ x, M.mem x (e.map X) ↔ M.mem x (e.map R₀) ∧ M.mem x E := by
  obtainₛ X,xX := ⟪x ∈ R₀ | GhLarsonNodeSat(T,H,L,F,r,x)⟫ using J
  refine ⟨X,xX,?_⟩
  intro x
  constructor
  · intro xx
    obtain ⟨y,yX,rfl⟩ := (e.full X x).mp xx
    obtain ⟨yr,yt⟩ := (xX y).mp yX
    exact ⟨e.mem.mpr yr,(src.read _ (fibre _ (e.mem.mpr yr))).mpr
      ((gh_larson_node_sat_full_iff Z W e src.graph.wf).mp yt)⟩
  · rintro ⟨xr,xe⟩
    obtain ⟨y,yr,rfl⟩ := (e.full R₀ x).mp xr
    exact e.mem.mpr ((xX y).mpr ⟨yr,(gh_larson_node_sat_full_iff Z W e src.graph.wf).mpr
      ((src.read _ (fibre _ xr)).mp xe)⟩)

/-- Apply the proven local forcing in the fibre, with the true WF,
grammar and root reflected from the same outer Boolean source. The
final soundness field of the fibre in the *outer* model still requires
the accompanying readout of the lifted partition table. -/
theorem gh_larson_source_fibre_chart {w R₀ δ S T H L F r : N.Domain} {R E : M.Domain}
    (src : GhLarsonBooleanSource Z (e.map w) R E (e.map δ) (e.map S)
      (e.map T) (e.map H) (e.map L) (e.map F) (e.map r))
    (fibre : M.MemberSubset (e.map R₀) R) (real : Baire_d J w R₀)
    (words : Fseq_space_d J w w S) :
    ∃ X C U P Q B τ Y,
      (∀ x, M.mem x (e.map X) ↔ M.mem x (e.map R₀) ∧ M.mem x E) ∧
      GhLarsonLocalFamily W w X T H L F C ∧
      GhLarsonPartitionForcing W w X C U P Q B ∧
      (∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a) ∧
      N.MemberSubset C Y ∧ N.MemberSubset P Y ∧
      (∀ x, N.mem x X → ∃ G, GhLarsonFilterOn P Q B Y G ∧ GhLarsonValueOn w τ G x) ∧
      (∀ G, GhLarsonFilterOn P Q B Y G →
        ∃ y, Fn0_d w w y ∧ GhLarsonValueOn w τ G y ∧ GhLarsonNodeSat W T H L F r y) := by
  obtain ⟨X,xX,trace⟩ := gh_larson_source_fibre Z W e src fibre
  have graph := gh_larson_cylinder_pull Z W e src.graph
  have ord := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr src.ordinal
  have sub := (image_subset_iff_l e.map e.inj e.full).mp src.nodes
  have realX x (xx : N.mem x X) : Fn0_d w w x :=
    fn0_of_function_l (ZF.modelsKP W) ((real.2 x).mp ((xX x).mp xx).1)
  obtain ⟨C,U,P,Q,B,τ,Y,chart⟩ :=
    gh_larson_local_generic_chart W real.1 words graph ord sub realX (e.mem.mp src.root)
      (fun x xx => ((xX x).mp xx).2)
  exact ⟨X,C,U,P,Q,B,τ,Y,trace,chart⟩

#print axioms gh_larson_node_sat_full_iff
#print axioms gh_larson_source_fibre
#print axioms gh_larson_source_fibre_chart
end UltimateL.Intro.RankMarker
