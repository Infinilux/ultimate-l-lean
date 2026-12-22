import UltimateL_WoodinCommonSmallCover
import UltimateL_WoodinCommonTail
import UltimateL_WoodinWilsonCheckedChart
import UltimateL_CommonOuter

/-! # Exact signed comparison for a Wilson chart in a common small probe

The pair may be born at the bounded stage. An elementary lift sends its
exact ground pair to a genuinely disjoint pair by the synchronous-product
rank. The ordinary common small forcing supplies coverage of every outer
real by the original pair. The branch chart then identifies each sign
separately, without reflecting an arbitrary branch across the elementary
embedding. The checked common diagram itself remains a hypothesis.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel
universe u v l r d g

private theorem elementary_ground_pair {A : Structure.{l}} {B : Structure.{r}}
    (ZA : A.Models ZF) (ZB : B.Models ZF) {f : A.Domain → B.Domain}
    (el : UltimateL.CaptureModel.Elementary A B f) {w R X H Y F T S : A.Domain}
    (g : GroundPair ZA w R X H Y F T S) :
    GroundPair ZB (f w) (f R) (f X) (f H) (f Y) (f F) (f T) (f S) := by
  let ρ : Env A 8 := ⟨fun i => [w,R,X,H,Y,F,T,S].get i,fun _ => w⟩
  let η := image_env_l f ρ
  let φ : Formula 1 8 := groundPair_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have sat : Formula.satisfies ρ φ := (groundPair_sat_l ZA ρ _ _ _ _ _ _ _ _).mpr g
  exact (groundPair_sat_l ZB η (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mp
    ((el φ (groundPair_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
      ρ η (fun _ => rfl)).mpr sat)

variable {M : Structure.{u}} {N : Structure.{v}} {A : Structure.{l}} {B : Structure.{r}} {D : Structure.{d}}
variable {C : M.Models ZFC} {CN : N.Models ZFC} (CA : A.Models ZFC) (CB : B.Models ZFC) (CD : D.Models ZFC)
local_alias "ZM" => ZFC.models_zf_l C
local_alias "ZA" => ZFC.models_zf_l CA
local_alias "ZB" => ZFC.models_zf_l CB
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
variable (p : FullMap M A) (q : FullMap N B) (i : FullMap A D)
variable {P U : A.Domain} (O : Cond_order_d A P U P) {G : D.Domain → Prop}
    (g : Generic_d D (i.map P) (i.map U) (i.map P) G)
local_alias "E" => extension_l D ZD (i.map P) (i.map U) (i.map P) G
local_alias "ON" => image_cond_order_l (ZF.modelsKP ZA) ZD.1 i.map i.inj i.full O
local_alias "ZE" => preserves_zf_l ON ZD g
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)

include CB in
/-- Exact comparison needs only the pointwise transfer of a positive
branch for each sign. In particular it does not require any maps from
the full grounds of the two stages. -/
private theorem wilson_exact_pair_of_sign_transfer
    (n : FullMap D E) (ng : ∀ a, Gval_d D (i.map P) (i.map U) (i.map P) G a (n.map a))
    (k : FullMap B E) (J : A.Domain → B.Domain) (el : Elementary A B J)
    {μ ω R X H Y F T S : A.Domain}
    (count : ∃ s : Nat → D.Domain, Function.Surjective s)
    (stage : SetCoveredStage i μ) (inf : A.IsInfiniteCardinal IA ω μ)
    (small : A.CardinalLessOrEqual IA P μ)
    (pair : GroundPair ZA ω R X H Y F T S)
    (cover : Cr_force_cover_d (M := A) P U ω Y F T S)
    (push : ∀ {t x},
      Tp_projection_d IE ((i.composed n).map ω) ((i.composed n).map ω)
        ((i.composed n).map Y) ((i.composed n).map F) ((i.composed n).map t) x →
      Tp_projection_d IE (k.map (J ω)) (k.map (J ω)) (k.map (J Y)) (k.map (J F)) (k.map (J t)) x) :
    let e := i.composed n
    let low := fun (t : A.Domain) x => Tp_projection_d IE (e.map ω)
      (e.map ω) (e.map Y) (e.map F) (e.map t) x
    let high := fun (t : A.Domain) x => Tp_projection_d IE (k.map (J ω))
      (k.map (J ω)) (k.map (J Y)) (k.map (J F)) (k.map (J t)) x
    (∀ x, Fn0_d (e.map ω) (e.map ω) x →
      (high T x ↔ low T x) ∧ (high S x ↔ low S x)) ∧
      ∀ a, Fn0_d ω ω a →
        (high T (e.map a) ↔ A.mem a X) ∧ (high S (e.map a) ↔ ¬ A.mem a X) := by
  intro e low high
  have gp := elementary_ground_pair ZA ZB el pair
  obtain ⟨V₀,range⟩ := stage.setRange
  obtain ⟨_,fc⟩ := force_complement_up_small CA i CD count range stage.cover inf small O pair cover
  let ξ : Env E 5 := ⟨fun t => n.map ([i.map ω,i.map Y,i.map F,i.map T,i.map S].get t),
    fun _ => n.map (i.map P)⟩
  have comp := (complement_sat_l ZE ξ).mp (checked_truth ZD ON g complement_m_freeClosed fc n.map ng (i.map P))
  obtain ⟨rb,ab,fb,tb,sb,oldb⟩ := gp
  have disj := disjoint_in_outer CB ZE k.map k.inj k.full rb.1 ab fb tb sb oldb
  obtain ⟨ra,aa,fa,ta,sa,olda⟩ := pair
  have both x (fx : Fn0_d (e.map ω) (e.map ω) x) :
      (high T x ↔ low T x) ∧ (high S x ↔ low S x) := by
    have cf : low T x ↔ ¬ low S x := comp x fx
    exact ⟨⟨fun ht => cf.mpr (fun ls => disj x ht (push ls)),push⟩,
      ⟨fun hs => Classical.byContradiction (fun ns => disj x (push (cf.mpr ns)) hs),push⟩⟩
  refine ⟨both,fun a f => ?_⟩
  have omegaE := image_omega_kp_l e.map e.inj e.full ZA (ZF.modelsKP ZE) ra.1
  have bb := both (e.map a) (image_fn0_weak_l (ZF.modelsKP ZA) ZE.1 e.map e.inj e.full f)
  have abs {t : A.Domain} (tree : Tree_d F t) :
      low t (e.map a) ↔ Tp_projection_d IA ω ω Y F t a :=
    ⟨tp_projection_reflect_l ZA ZE e.map e.inj e.full ra.1 omegaE (ZFC.dc_l IA CA ra.1)
        aa fa tree (fn0_function_l (ZF.modelsKP ZA) f),
      Tp_projection_d.image_l ZA ZE e.map e.inj e.full aa⟩
  exact ⟨bb.1.trans ((abs ta).trans (olda a f).1),bb.2.trans ((abs sa).trans (olda a f).2)⟩

include CB in
/-- Rank-local exact signed comparison in the actual probe. The chart
is a literal set in the probe extension; neither stage is required
to be a forcing extension of the whole source or target universe. -/
theorem wilson_exact_pair_with_literal_chart
    (n : FullMap D E) (ng : ∀ a, Gval_d D (i.map P) (i.map U) (i.map P) G a (n.map a))
    (k : FullMap B E) (J : A.Domain → B.Domain) (el : Elementary A B J)
    {μ ω R X H Y F T S : A.Domain}
    (count : ∃ s : Nat → D.Domain, Function.Surjective s)
    (stage : SetCoveredStage i μ) (inf : A.IsInfiniteCardinal IA ω μ)
    (small : A.CardinalLessOrEqual IA P μ)
    (pair : GroundPair ZA ω R X H Y F T S)
    (cover : Cr_force_cover_d (M := A) P U ω Y F T S)
    (sameOmega : (i.composed n).map ω = k.map (J ω))
    (fixed : ∀ m, A.mem m ω → (i.composed n).map m = k.map (J m))
    {chart : E.Domain}
    (chartFn : E.IsSetFunctionFromTo IE chart ((i.composed n).map Y) (k.map (J Y)))
    (rows : ∀ y, A.mem y Y → Entry_d E ((i.composed n).map y) (k.map (J y)) chart) :
    let e := i.composed n
    let low := fun (t : A.Domain) x => Tp_projection_d IE (e.map ω)
      (e.map ω) (e.map Y) (e.map F) (e.map t) x
    let high := fun (t : A.Domain) x => Tp_projection_d IE (k.map (J ω))
      (k.map (J ω)) (k.map (J Y)) (k.map (J F)) (k.map (J t)) x
    (∀ x, Fn0_d (e.map ω) (e.map ω) x →
      (high T x ↔ low T x) ∧ (high S x ↔ low S x)) ∧
      ∀ a, Fn0_d ω ω a →
        (high T (e.map a) ↔ A.mem a X) ∧ (high S (e.map a) ↔ ¬ A.mem a X) := by
  apply wilson_exact_pair_of_sign_transfer CA CB CD i O g n ng k J el count stage inf small pair cover
  intro t x src
  have gp := elementary_ground_pair ZA ZB el pair
  obtain ⟨rb,_,fb,_,_,_⟩ := gp
  obtain ⟨ra,aa,fa,_,_,_⟩ := pair
  have target := image_fseq_l ZB ZE k.map k.inj k.full rb.1
    (image_omega_kp_l k.map k.inj k.full ZB (ZF.modelsKP ZE) rb.1) fb
  exact later_projection_of_literal_chart ZA ZB ZE (i.composed n) J el k ra.1 aa fa target
    sameOmega fixed chartFn rows src

include CB in
/-- Agreement of both signs at every real of the actual ordinary probe,
and exact agreement with the original set on checked bounded-stage reals. -/
theorem wilson_exact_pair_in_common_probe
    (n : FullMap D E) (ng : ∀ a, Gval_d D (i.map P) (i.map U) (i.map P) G a (n.map a))
    (k : FullMap B E) {δ T₀ V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed C CN δ T₀ j s) (cut : CutCopy M N T₀ j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T₀)
    (J : A.Domain → B.Domain) (el : UltimateL.CaptureModel.Elementary A B J)
    (lifted : ∀ a, J (p.map a) = q.map (j a))
    (checked : ∀ a, M.mem a T₀ → n.map (i.map (p.map a)) = k.map (q.map (c a)))
    {H Y ω : M.Domain} (hY : M.mem Y T₀) (hw : M.IsOmega ω) (omegaBelow : M.mem ω δ)
    (alphabet : M.IsCartesianProduct I Y ω H)
    {μ R X F T S : A.Domain}
    (count : ∃ s : Nat → D.Domain, Function.Surjective s)
    (stage : SetCoveredStage i μ) (inf : A.IsInfiniteCardinal IA (p.map ω) μ)
    (small : A.CardinalLessOrEqual IA P μ)
    (pair : GroundPair ZA (p.map ω) R X (p.map H) (p.map Y) F T S)
    (cover : Cr_force_cover_d (M := A) P U (p.map ω) (p.map Y) F T S) :
    let e := i.composed n
    let low := fun (t : A.Domain) x => Tp_projection_d IE (e.map (p.map ω))
      (e.map (p.map ω)) (e.map (p.map Y)) (e.map F) (e.map t) x
    let high := fun (t : A.Domain) x => Tp_projection_d IE (k.map (J (p.map ω)))
      (k.map (J (p.map ω))) (k.map (J (p.map Y))) (k.map (J F)) (k.map (J t)) x
    (∀ x, Fn0_d (e.map (p.map ω)) (e.map (p.map ω)) x →
      (high T x ↔ low T x) ∧ (high S x ↔ low S x)) ∧
      ∀ a, Fn0_d (p.map ω) (p.map ω) a →
        (high T (e.map a) ↔ A.mem a X) ∧ (high S (e.map a) ↔ ¬ A.mem a X) := by
  apply wilson_exact_pair_of_sign_transfer CA CB CD i O g n ng k J el count stage inf small pair cover
  intro t x src
  have gp := elementary_ground_pair ZA ZB el pair
  obtain ⟨rb,_,fb,_,_,_⟩ := gp
  obtain ⟨_,_,fa,_,_,_⟩ := pair
  have target := image_fseq_l ZB ZE k.map k.inj k.full rb.1
    (image_omega_kp_l k.map k.inj k.full ZB (ZF.modelsKP ZE) rb.1) fb
  exact later_projection_of_checked_seed ZA ZB ZE p q (i.composed n) k h cut sc rank vt J
    (BranchTransfer.of_elementary ZA ZB J el) lifted checked hY hw omegaBelow alphabet fa target src

#print axioms wilson_exact_pair_with_literal_chart
#print axioms wilson_exact_pair_in_common_probe
variable {E₀ : Structure.{g}}

/-- The source pair need only cover the actual raised-stage reals. Transfer
each later branch through the same literal chart, then use disjointness
of the lifted pair to identify both signs. No source-side covering
assertion is made about reals added by the common probe itself. -/
theorem wilson_exact_signs_on_raised_reals
    (za : A.Models ZF) (cb : B.Models ZFC) (zd : D.Models ZF) (ze : E₀.Models ZF)
    (raise : FullMap A D) (outer : FullMap D E₀) (k : FullMap B E₀)
    (J : A.Domain → B.Domain) (el : Elementary A B J)
    {ω Rr X H Y F T S : A.Domain}
    (pair : GroundPair za ω Rr X H Y F T S)
    (raised : ∀ x, Fn0_d (raise.map ω) (raise.map ω) x →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP zd)) (raise.map ω)
        (raise.map ω) (raise.map Y) (raise.map F) (raise.map T) x ↔
        ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP zd)) (raise.map ω)
          (raise.map ω) (raise.map Y) (raise.map F) (raise.map S) x))
    (sameOmega : (raise.composed outer).map ω = k.map (J ω))
    (fixed : ∀ m, A.mem m ω → (raise.composed outer).map m = k.map (J m))
    {chart : E₀.Domain} (chartFn : E₀.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ze)) chart
      ((raise.composed outer).map Y) (k.map (J Y)))
    (rows : ∀ y, A.mem y Y → Entry_d E₀ ((raise.composed outer).map y) (k.map (J y)) chart) :
    let low := fun (t : A.Domain) x => Tp_projection_d (kp_pair_l (ZF.modelsKP zd)) (raise.map ω)
      (raise.map ω) (raise.map Y) (raise.map F) (raise.map t) x
    let high := fun (t : A.Domain) x => Tp_projection_d (kp_pair_l (ZF.modelsKP ze)) (k.map (J ω))
      (k.map (J ω)) (k.map (J Y)) (k.map (J F)) (k.map (J t)) x
    ∀ x, Fn0_d (raise.map ω) (raise.map ω) x →
      (high T (outer.map x) ↔ low T x) ∧ (high S (outer.map x) ↔ low S x) := by
  intro low high x real
  let zb := ZFC.models_zf_l cb
  obtain ⟨rb,ab,fb,tb,sb,oldb⟩ := elementary_ground_pair za zb el pair
  have disj := disjoint_in_outer cb ze k.map k.inj k.full rb.1 ab fb tb sb oldb
  obtain ⟨ra,aa,fa,_,_,_⟩ := pair
  have alphabet := image_product_l (hEN:=zd.1) (hPN:=KP.exists_pair (ZF.modelsKP zd))
    raise.map raise.inj raise.full aa
  have target := image_fseq_l zb ze k.map k.inj k.full rb.1
    (image_omega_kp_l k.map k.inj k.full zb (ZF.modelsKP ze) rb.1) fb
  have push {t} (p : low t x) : high t (outer.map x) :=
    later_projection_of_literal_chart za zb ze (raise.composed outer) J el k ra.1 aa fa target
      sameOmega fixed chartFn rows (Tp_projection_d.image_l zd ze outer.map outer.inj outer.full alphabet p)
  have total : low T x ↔ ¬ low S x := raised x real
  exact ⟨⟨fun ht => total.mpr (fun hs => disj _ ht (push hs)),push⟩,
    ⟨fun hs => Classical.byContradiction (fun no => disj _ (push (total.mpr no)) hs),push⟩⟩

#print axioms wilson_exact_signs_on_raised_reals

end UltimateL.Intro.WeakCollapse
