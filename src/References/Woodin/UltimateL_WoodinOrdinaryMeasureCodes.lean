import UltimateL_WoodinOrdinaryMeasures
import UltimateL_LevySolovayTrace
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! # Ordinal coding and old generators for actual weak measures
The support furnished by absorption can be new. Code it once, on a single
ground ordinal, then push every finite-word measure to the corresponding
old carrier. The push and its old trace work for all measure-one sets.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.LevySolovay
universe u
variable {M : Structure.{u}}

private theorem word_map (Z : M.Models ZF) {H Ω c n X Y : M.Domain}
    (code : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) c H Ω)
    (src : Rq_words_d n H X) (dst : Rq_words_d n Ω Y) :
    ∃ L, Fn0_d X Y L ∧ ∀ p q, Rd_entry_d p q L ↔ M.mem p X ∧
      Fseq_recode_d (kp_pair_l (ZF.modelsKP Z)) c p q := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ (point) L,fn,rows := ⟪p ∈ X ↦ q ∈ Y | Fseq_recode_d(c,p,q)⟫ using I
  case value =>
    intro p hp
    obtain ⟨q,fq,rec⟩ := ZF.fseq_compose_l I Z code.1 (fn0_function_l (ZF.modelsKP Z) ((src p).mp hp))
    exact ⟨q,(dst q).mpr (fn0_of_function_l (ZF.modelsKP Z) fq),rec,fun _ h => rec.unique_l I Z.1 h⟩
  exact ⟨L,fn0_of_function_l (ZF.modelsKP Z) fn,rows⟩

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U z : M.Domain} {G : M.Domain → Prop} (O : Cond_order_d M P U z)
  (g : Generic_d M P U z G)
local_alias "E" => extension_l M Z P U z G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U z G a (e.map a))
variable {w κ μ k : M.Domain}

/-- The same old measure both refines new sections and pulls every
one of its old large generators back to a large set upstairs. -/
def OldWordBasis (V c : E.Domain) (Ω κ : M.Domain) : Prop :=
    ∀ ν, E.mem ν V → ∃ n X₀ U₀, M.mem n w ∧ M.IsFunctionSpace I X₀ n Ω ∧
      FilterZF.Maximal_d (ℳ := M) X₀ U₀ ∧ Ed_complete_d κ X₀ U₀ ∧
      (∀ W, M.mem W U₀ → ∃ B, E.mem B ν ∧ ∀ p, E.mem p B →
        ∃ q, E.mem q (e.map W) ∧ Fseq_recode_d J c p q) ∧
      ∀ A, E.mem A ν → ∃ W, M.mem W U₀ ∧ ∀ q, E.mem q (e.map W) →
        ∃ p, E.mem p A ∧ Fseq_recode_d J c p q

include O g ground in
/-- On the one ordinal alphabet every member of the *actual* countable
pool has an actual ground complete trace. For any original large section
there is an old trace-large generator all of whose words are recodings of
members of that section; `U₀` is selected before that section is given. -/
theorem old_word_generators {H V c : E.Domain} {Ω : M.Domain}
    (hw : M.IsOmega w) (code : E.IsSetInjectionFromTo J c H (e.map Ω))
    (pool : Rq_complete_pool_d (e.map w) H (e.map κ) V)
    (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k P μ) :
    OldWordBasis C O g e (w := w) V c Ω κ := by
  intro ν hν
  obtain ⟨n,X,nw,src,ul,cl⟩ := pool ν hν
  obtain ⟨n,nw',rfl⟩ := (e.full w n).mp nw
  obtain ⟨X₀,fs⟩ := ZF.exists_functionSpace Z I n Ω
  have hwE := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have dst := rq_words_image_l Z ZE e.map e.inj e.full hw hwE nw' ((rq_words_l Z).mpr fs)
  obtain ⟨L,fn,read⟩ := word_map ZE code src dst
  obtain ⟨τ,push,ulτ⟩ := ed_push_measure_l ZE ul fn
  have clτ := ed_push_complete_l ZE ul.1 fn push cl
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨e',ck,_,_⟩ := check_map_l O Z g gb
  have eq : e'=e.map := funext fun x => (gval_check_map_l O Z g gb e' ck x (e.map x)).mp (ground x)
  subst e'
  obtain ⟨U₀,ul₀,cl₀,tr,basis⟩ := restriction_renewal C O g e gb ck ulτ clτ hμ size
  refine ⟨n,X₀,U₀,nw',fs,ul₀,cl₀,?_,?_⟩
  · intro W hw₀
    obtain ⟨_,B,bν,pull⟩ := (push _).mp ((tr W).mp hw₀)
    refine ⟨B,bν,fun p hp => ?_⟩
    obtain ⟨_,q,hq,pq⟩ := (pull p).mp hp
    exact ⟨q,hq,((read p q).mp pq).2⟩
  intro A hA
  let hZF := ZE
  have ext := ZE.1
  obtainₛ Y,image := ⟪q ∈ e.map X₀ | ∃ p ∈ A, Rd_entry_d(p,q,L)⟫
  obtain ⟨B,pull⟩ := ed_pull_l ZE X L Y
  have sub : E.MemberSubset A B := by
    intro p hp
    have hx := ul.1.1 A hA p hp
    obtain ⟨q,hq,pq⟩ := fn.2.1 p hx
    exact (pull p).mpr ⟨hx,q,(image q).mpr ⟨hq,p,hp,pq⟩,pq⟩
  have yt := (push Y).mpr ⟨fun q hq => ((image q).mp hq).1,B,
    ul.1.2.2.1 A B hA sub (fun p hp => ((pull p).mp hp).1),pull⟩
  obtain ⟨_,W,hw₀,wy⟩ := (basis Y).mp yt
  refine ⟨W,hw₀,fun q hq => ?_⟩
  obtain ⟨_,p,hp,pq⟩ := (image q).mp (wy q hq)
  exact ⟨p,hp,((read p q).mp pq).2⟩

/-- A genuine enumeration, including surjectivity. The product cannot be
empty here: one of the two signed measured projections holds at id_ω. -/
private theorem enumerate_gates {N : Structure.{u}} (CN : N.Models ZFC) {w W V Y : N.Domain}
    (hw : N.IsOmega w) (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) w w W)
    (small : N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) V w)
    (point : ∃ ν, N.mem ν V) (pair : N.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) Y W V) :
    ∃ t, Fn0_d w Y t ∧ N.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) Y t := by
  let z := ZFC.models_zf_l CN
  let I := kp_pair_l (ZF.modelsKP z)
  obtainₛ id,hi := ⟪idₛ(w)⟫ using I
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨ν,hν⟩ := point
  obtain ⟨a,tag⟩ := I.total o ν
  have aY := (pair a).mpr ⟨o,(words o).mpr ⟨o,ow,ds_empty_fun_l I empty⟩,ν,hν,tag⟩
  obtain ⟨ι,into⟩ := ZF.countable_product_l I z hw (ZF.countable_fseq_l I z hw ⟨id,hi.1⟩ words) small pair
  obtain ⟨t,ft,back⟩ := ZF.injection_retract_l I z into (fun _ h => h) aY
  exact ⟨t,fn0_of_function_l (ZF.modelsKP z) ft,fun b => ⟨fun h => by
    obtain ⟨n,_,bn⟩ := into.1.2.2 b h
    exact ⟨n,back b n bn⟩,fun ⟨_,h⟩ => ft.output_mem_of_pairMember h⟩⟩

/-- A simultaneous ordinal-coded signed chart in the actual ordinary
extension. The alphabet, product, finite-word spaces, and all measure
carriers are checked. The two high trees need not themselves be checked. -/
structure SignedOldChart (w κ Ω Q F W : M.Domain) (a H Y L T S V c b T' S' : E.Domain) : Prop where
  ordinal : M.IsOrdinal Ω
  pair : M.IsCartesianProduct I Q w Ω
  words : Fseq_space_d I w Q F
  realWords : Fseq_space_d I w w W
  code : E.IsSetBijectionFromTo J c H (e.map Ω)
  adapter : CoordInj ZE (e.map w) H (e.map Ω) Y (e.map Q) c b
  sourcePair : E.IsCartesianProduct J Y (e.map w) H
  sourceWords : Fseq_space_d J (e.map w) Y L
  positive : Tree_d L T
  negative : Tree_d L S
  codedPositive : Tree_d (e.map F) T'
  codedNegative : Tree_d (e.map F) S'
  nodePos : ∀ q, E.mem q T' ↔ E.mem q (e.map F) ∧ ∃ p, E.mem p T ∧ Fseq_recode_d J b p q
  nodeNeg : ∀ q, E.mem q S' ↔ E.mem q (e.map F) ∧ ∃ p, E.mem p S ∧ Fseq_recode_d J b p q
  pool : Rq_complete_pool_d (e.map w) H (e.map κ) V
  count : E.CardinalLessOrEqual J V (e.map w)
  gates : ∃ D t, E.IsCartesianProduct J D (e.map W) V ∧ Fn0_d (e.map w) D t ∧ E.IsRangeOf J D t
  lifts : OldWordBasis C O g e (w := w) V c Ω κ
  signs : ∀ x, Fn0_d (e.map w) (e.map w) x →
    (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) T' x ↔ E.mem x a) ∧
    (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) S' x ↔ ¬ E.mem x a) ∧
    (E.mem x a ↔ Td_measured_projection_d (e.map w) H Y T V x) ∧
    (¬ E.mem x a ↔ Td_measured_projection_d (e.map w) H Y S V x)

include O g ground in
theorem ordinary_signed_old_chart (pc : Wd_proper_d I) (hw : M.IsOmega w)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ) (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k P μ)
    {r a : E.Domain} (real : Baire_d J (e.map w) r)
    (sub : E.MemberSubset a r) (ub : UniversalBaire (M := E) (e.map w) r a) :
    ∃ Ω Q F W H Y L T S V c b T' S', SignedOldChart C O g e w κ Ω Q F W a H Y L T S V c b T' S' := by
  let CE := preserves_zfc_l O C g
  have okE := image_ordinal_l e.map e.inj e.full Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZE)) ok
  obtain ⟨H,Y,L,T,S,V,pr,ws,tp,ts,cnt,pool,laws⟩ :=
    forcing_weak_measured_pair C O g e ground pc hw real sub ub okE (e.mem.mpr wk)
  obtain ⟨θ,card,bijection⟩ := ZFC.cardinal_rep_l J CE H
  obtain ⟨c,code⟩ := bijection.symm ZE J
  obtain ⟨Ω,ord,rfl⟩ := every_ordinal_old Z O g e ground card.1
  obtainₛ Q,pair := ⟪w × Ω⟫ using I
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtain ⟨W,ws₀⟩ := ZF.fseq_space_exists_l I Z hw w
  have prE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full pair
  have fsE := image_fseq_l Z ZE e.map e.inj e.full hw real.1 fs
  obtain ⟨b,adapter⟩ := exists_coord_inj ZE pr prE code.1
  obtain ⟨T',tp',nt,pt⟩ := recode_tree_of_inj ZE real.1 adapter ws fsE tp
  obtain ⟨S',ts',ns,ps⟩ := recode_tree_of_inj ZE real.1 adapter ws fsE ts
  let ew := e.map w
  let wordSet := e.map W
  obtainₛ D,dprod := ⟪wordSet × V⟫ using J
  obtainₛ id,hi := ⟪idₛ(ew)⟫ using J
  have h := laws id (fn0_of_function_l (ZF.modelsKP ZE) hi.1.1)
  have hit : ∃ f, Fn0_d (e.map w) V f := by
    by_cases yes : E.mem id a
    · obtain ⟨f,fn,_⟩ := h.2.2.1.mp yes
      exact ⟨f,fn⟩
    · obtain ⟨f,fn,_⟩ := h.2.2.2.mp yes
      exact ⟨f,fn⟩
  obtain ⟨f,fn⟩ := hit
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨ν,νV,_⟩ := fn.2.1 (e.map o) (e.mem.mpr ow)
  obtain ⟨t,ft,onto⟩ := enumerate_gates CE real.1
    (image_fseq_l Z ZE e.map e.inj e.full hw real.1 ws₀) cnt ⟨ν,νV⟩ dprod
  refine ⟨Ω,Q,F,W,H,Y,L,T,S,V,c,b,T',S',ord,pair,fs,ws₀,code,adapter,pr,ws,tp,ts,tp',ts',nt,ns,
    pool,cnt,⟨D,t,dprod,ft,onto⟩,old_word_generators C O g e ground hw code.1 pool hμ size,?_⟩
  intro x fx
  have h := laws x fx
  exact ⟨(pt x).trans h.1,(ps x).trans h.2.1,h.2.2⟩

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
