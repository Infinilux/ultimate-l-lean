import UltimateL_WoodinRStarProjection
import UltimateL_WoodinBoundedNativeTail

/-!
# Complementing pairs on the actual ℝ* at any uncountable cardinal

Between two bounded stages of the prescribed generic, extract that very
interval's generic and use the birth-stage forcing assertion there. The
interval has size <δ in the birth model. No inaccessible bound, spare
generic, cover of the final extension, or external countability is used.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures OrdinaryTailProof
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Only the original small-poset assertion at tree birth. -/
def SmallComplement {A : Structure.{u}} (W : A.Models ZF) (δ w Y F T S : A.Domain) : Prop :=
  ∀ P R, A.CardinalLess (kp_pair_l (ZF.modelsKP W)) P δ →
    Cond_order_d A P R P → QComplements (M:=A) P R w Y F T S

section Interval
variable {w δ α β K₀ P₀ U₀ K₁ P₁ U₁ : M.Domain}
    (lo : Levy Z w α K₀ P₀ U₀) (mid : Levy Z w β K₁ P₁ U₁)
    {H G : M.Domain → Prop} (h : Generic_d M P₀ U₀ P₀ H) (g : Generic_d M P₁ U₁ P₁ G)
local_alias "N" => extension_l M Z P₀ U₀ P₀ H
local_alias "D" => extension_l M Z P₁ U₁ P₁ G
local_alias "W" => preserves_zf_l (Levy.poset Z lo) Z h
local_alias "V" => preserves_zf_l (Levy.poset Z mid) Z g
variable (j : FullMap M N) (jg : ∀ a, Gval_d M P₀ U₀ P₀ H a (j.map a))

include jg in
private theorem interval_comp (hw : M.IsOmega w) (wd : M.mem w δ)
    (card : M.IsCardinal I δ) (bd : M.mem β δ) (oa : M.IsOrdinal α) (ab : M.MemberSubset α β)
    (same : ∀ p, H p ↔ M.mem p P₀ ∧ G p) {Y F T S : N.Domain}
    (all : SmallComplement W (j.map δ) (j.map w) Y F T S) :
    ∃ i : FullMap N D,
      (∀ x τ, Qval_d M P₀ U₀ P₀ H τ x → Qval_d M P₁ U₁ P₁ G τ (i.map x)) ∧
      Complement V (fun n => i.map ([j.map w,Y,F,T,S].get n)) := by
  have eq : H = fun p => M.mem p P₀ ∧ G p := funext fun p => propext (same p)
  subst H
  obtain ⟨B,R,tail,small,L,gl,_,i,keep,f,fm,_,onto,over⟩ :=
    bounded_native_tail C Z (FullMap.identity M) h j jg hw wd bd oa ab
      (K₀:=K₀) (K:=K₁) (P:=P₁) (U:=U₁) lo mid g card
  let Z₀ := preserves_zf_l (Levy.poset Z lo) Z h
  let O := image_cond_order_l (ZF.modelsKP Z) Z₀.1 j.map j.inj j.full (tail.poset C)
  have force := (qComplements_iff ..).mp (all (j.map B) (j.map R) small O)
  let ρ : Env D 5 := ⟨fun n => i.map ([j.map w,Y,F,T,S].get n),fun _ => i.map (j.map B)⟩
  have truth := checked_truth Z₀ O gl complement_m_freeClosed force
    (fun a => f (i.map a)) (fun a => (over a (i.map a)).mp rfl) (j.map B)
  exact ⟨i,keep,(complement_sat_l V ρ).mp ((formula_image_l f onto fm complement_m ρ).mpr truth)⟩
end Interval

variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
variable (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

/-- The same names that carry the bounded trees and their alphabet
also witness complementarity on every new real of the higher stage. -/
theorem complement_between (hw : M.IsOmega w) (wd : M.mem w δ) (card : M.IsCardinal I δ)
    (s t : Stage) (le : M.MemberSubset s.α t.α) {Y F T S : s.model.Domain}
    (all : SmallComplement (ZFC.models_zf_l s.zfc) (s.j.map δ) (s.j.map w) Y F T S) :
    ∃ i : FullMap s.model t.model, SameStageNames s t i ∧
      Complement (ZFC.models_zf_l t.zfc) (fun n => i.map ([s.j.map w,Y,F,T,S].get n)) := by
  obtain ⟨_,emb,edge⟩ := initial_embedding C s.low t.low (card.1.mem s.lt) le hw
  have sub p (hp : M.mem p s.P₀) := (emb.domain p p ((edge p p).mpr ⟨hp,rfl⟩)).2.2.1
  obtain ⟨i,keep,comp⟩ := interval_comp C s.low t.low s.gen t.gen s.j s.ground hw wd card
    t.lt (card.1.mem s.lt) le (fun p => ⟨fun h => ⟨h.1,sub p h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩) all
  refine ⟨i,⟨?_,keep⟩,comp⟩
  intro a
  obtain ⟨p,τ,hp,ck,ev⟩ := s.ground a
  have lift : Gval_d M t.P₀ t.R₀ t.P₀ (fun p => M.mem p t.P₀ ∧ G p) a (i.map (s.j.map a)) :=
    ⟨p,τ,⟨sub p hp.1,hp.2⟩,ck,keep _ _ ev⟩
  exact lift.unique_l (Levy.poset Z t.low) Z t.gen (t.ground a)

include hi g eg in
/-- Literal complementary endpoint projections, on precisely the
standard derived reals. An arbitrary new endpoint real is not used. -/
theorem projections_complement_on_rstar (hw : M.IsOmega w) (wd : M.mem w δ)
    (card : M.IsCardinal I δ) (s : Stage)
    {Ω Q F : M.Domain} (q : M.IsCartesianProduct I Q w Ω) (words : Fseq_space_d I w Q F)
    {T S : s.model.Domain} (tree : Tree_d (s.j.map F) T) (opp : Tree_d (s.j.map F) S)
    (all : SmallComplement (ZFC.models_zf_l s.zfc) (s.j.map δ) (s.j.map w)
      (s.j.map Q) (s.j.map F) T S) {x : E.Domain} (r : StandardRStar Z w δ P U G x) :
    Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map T) x ↔
    ¬ Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map S) x := by
  obtain ⟨t,le,y,fy,rfl⟩ := (standard_after_iff C hi g eg hw card.1 s x).mp r
  obtain ⟨i,names,comp⟩ := complement_between C hw wd card s t le all
  have pos := projection_at_stage hi g s t i names hw q words tree fy
  have neg := projection_at_stage hi g s t i names hw q words opp fy
  have checked : Fn0_d (i.map (s.j.map w)) (i.map (s.j.map w)) y :=
    (names.1 w).symm ▸ fy
  have signs := comp y checked
  rw [← pos,← neg]
  simpa only [names.1 w] using
    (show Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)))
      (i.map (s.j.map w)) (i.map (s.j.map w)) (i.map (s.j.map Q)) (i.map (s.j.map F)) (i.map T) y ↔
      ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)))
      (i.map (s.j.map w)) (i.map (s.j.map w)) (i.map (s.j.map Q)) (i.map (s.j.map F)) (i.map S) y
      from signs)

/-- An actual partition of the given endpoint set R, with each piece
characterized by a literal bounded projection union. -/
structure SignedUnion (s : OrdinaryHCStage (w:=w) (δ:=δ) C e)
    (Q F T S : s.model.Domain) (R A B : E.Domain) : Prop where
  pos : ∀ x, E.mem x A ↔ StageProjectionUnion s Q F T x
  neg : ∀ x, E.mem x B ↔ StageProjectionUnion s Q F S x
  cover : ∀ x, E.mem x R ↔ E.mem x A ∨ E.mem x B
  disjoint : ∀ x, E.mem x A → ¬ E.mem x B

include hi g eg in
/-- Both signs are *sets* of the full extension. The tree alphabet may
initially be given by a birth-model ordinal. The positive and negative
sets agree with the original birth set and its complement on old reals. -/
theorem signed_union_exists (hw : M.IsOmega w) (wd : M.mem w δ) (card : M.IsCardinal I δ)
    {R : E.Domain} (star : ∀ x, E.mem x R ↔ StandardRStar Z w δ P U G x) (s : Stage)
    {R₀ X Ω Q F T S : s.model.Domain} (ord : s.model.IsOrdinal Ω)
    (pair : GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R₀ X Ω Q F T S)
    (all : SmallComplement (ZFC.models_zf_l s.zfc) (s.j.map δ) (s.j.map w) Q F T S) :
    ∃ A B, SignedUnion C s Q F T S R A B ∧
      ∀ y, Fn0_d (s.j.map w) (s.j.map w) y →
        (E.mem (s.i.map y) A ↔ s.model.mem y X) ∧ (E.mem (s.i.map y) B ↔ ¬ s.model.mem y X) := by
  obtain ⟨Ω',_,rfl⟩ := every_ordinal_old Z (Levy.poset Z s.low) s.gen s.j s.ground ord
  let W := ZFC.models_zf_l s.zfc
  obtain ⟨Q',q⟩ := ZF.exists_cartesianProduct Z I w Ω'
  obtain ⟨F',words⟩ := ZF.fseq_space_exists_l I Z hw Q'
  have q' := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    s.j.map s.j.inj s.j.full q
  have eq := W.1.eq_of_same_members _ _ (fun x => (pair.2.1 x).trans (q' x).symm)
  subst Q
  have words' := image_fseq_l Z W s.j.map s.j.inj s.j.full hw pair.1.1 words
  have eq' := W.1.eq_of_same_members _ _ (fun x => (pair.2.2.1 x).trans (words' x).symm)
  subst F
  obtain ⟨_,_,_,tr,op,read⟩ := pair
  have zf := ZE
  let a := e.map w
  let b := e.map Q'
  let f := e.map F'
  let tp := s.i.map T
  let tn := s.i.map S
  obtainₛ A,pos := ⟪x ∈ R | tp_projection_sat_l(a,a,b,f,tp,x)⟫ using J
  obtainₛ B,neg := ⟪x ∈ R | tp_projection_sat_l(a,a,b,f,tn,x)⟫ using J
  have onStar := fun {x} (rx : E.mem x R) =>
    projections_complement_on_rstar C hi g eg hw wd card s q words tr op all ((star x).mp rx)
  refine ⟨A,B,⟨fun x => (pos x).trans ((and_congr_left' (star x)).trans
      (stage_projection_eq_rstar C hi g eg hw card.1 s q words tr x).symm),
    fun x => (neg x).trans ((and_congr_left' (star x)).trans
      (stage_projection_eq_rstar C hi g eg hw card.1 s q words op x).symm),?_,?_⟩,?_⟩
  · intro x
    rw [pos,neg]
    constructor
    · intro hx
      by_cases hp : Tp_projection_d J a a b f tp x
      · exact .inl ⟨hx,hp⟩
      · exact .inr ⟨hx,Classical.byContradiction (fun hn => hp ((onStar hx).mpr hn))⟩
    · exact fun h => h.elim And.left And.left
  · intro x xp xn
    obtain ⟨rx,hp⟩ := (pos x).mp xp
    exact (onStar rx).mp hp ((neg x).mp xn).2
  · intro y fy
    have old := (star (s.i.map y)).mpr (standard_of_stage C hi g eg hw card.1 s fy)
    have idNames : SameStageNames s s (FullMap.identity s.model) := ⟨fun _ => rfl,fun _ _ h => h⟩
    have p := projection_at_stage hi g s s _ idNames hw q words tr fy
    have n := projection_at_stage hi g s s _ idNames hw q words op fy
    exact ⟨(pos _).trans ((and_iff_right old).trans (p.symm.trans (read y fy).1)),
      (neg _).trans ((and_iff_right old).trans (n.symm.trans (read y fy).2))⟩

#print axioms complement_between
#print axioms projections_complement_on_rstar
#print axioms signed_union_exists

end UltimateL.Intro.WeakCollapse.ProductLevy

