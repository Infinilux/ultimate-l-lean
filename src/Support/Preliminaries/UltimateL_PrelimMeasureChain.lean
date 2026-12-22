import UltimateL_CountableLabels
import UltimateL_PrelimDirected

/-! # Internal induction for the measurable-cardinal chain
Only the set relation coded by the current model is used in the two
transfinite inductions. In the omega-standard version, standardness is
used to read external elementary submodels, not as ambient foundation.
-/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} {ω μ U X R A s i Y T H f V ρ Γ b t B Q F L P : M.Domain}
    (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ord(" R ")" => (fun x y => Rd_entry_d (M := M) x y R)
local notation "Stage" => XCond I Kind.full ω μ (fun x y => Rd_entry_d (M := M) x y R) A [μ,U,T]


include C in
theorem member_induction_on_set {P : M.Domain → Prop} (ord : M.IsOrdinal μ)
    (coding : ∃ D, ∀ i, M.mem i D ↔ M.mem i μ ∧ ¬P i)
    (outside : ∀ i, ¬ M.mem i μ → P i)
    (step : ∀ i, (∀ j, M.mem j i → P j) → P i) (i) : P i := by
  obtain ⟨D,rules⟩ := coding
  apply Classical.byContradiction
  intro bad
  have im := Classical.byContradiction fun h => bad (outside i h)
  obtain ⟨j,hj,min⟩ := KP.mem_minimal_exists_d K ⟨i,(rules i).mpr ⟨im,bad⟩⟩
  obtain ⟨jm,h⟩ := (rules j).mp hj
  apply h
  apply step
  intro t tj
  exact Classical.byContradiction fun he => min t
    ((rules t).mpr ⟨ord.transitive _ jm _ tj,he⟩) tj

include C in
theorem progress_bad (μ B V F Q : M.Domain) :
    ∃ D, ∀ i, M.mem i D ↔ M.mem i μ ∧ ¬(M.mem i μ → ∀ X, M.PairMember I i X F →
      (M.mem X Q ∧ Progress M B V X) ∧
      ∀ k Y, M.mem k i → M.PairMember I k Y F → M.MemberSubset Y X) := by
  obtainₛ D,h := ⟪i ∈ μ | ¬ (i ∈ μ → ∀ X, Rd_entry_d(i,X,F) →
    (X ∈ Q ∧ B ⊆ X ∧ (∀ x ∈ V, x ∈ X → x ∈ B)) ∧
    (∀ k Y, k ∈ i → Rd_entry_d(k,Y,F) → Y ⊆ X))⟫
  refine ⟨D,fun i => (h i).trans (and_congr Iff.rfl (not_congr ?_))⟩
  constructor
  · intro t im x ix
    obtain ⟨⟨q,bx,agr⟩,mono⟩ := t im x ix
    exact ⟨⟨q,⟨bx,agr⟩⟩,mono⟩
  · intro t im x ix
    obtain ⟨⟨q,hp⟩,mono⟩ := t im x ix
    exact ⟨⟨q,hp.extendsBase,hp.agrees⟩,mono⟩

set_predicate Reach_d / reach_m (μ L i) in M using (Extensional M) :=
  ⟪∀ Y, Rd_entry_d(i,Y,L) → ∀ k ∈ i,
    ∃ t ∈ Y, t ∈ μ ∧ (Formula.satisfies_extensionalEq_iff_eq(k,t) ∨ k ∈ t)⟫

include C in
theorem reach_bad (μ L : M.Domain) :
    ∃ D, ∀ i, M.mem i D ↔ M.mem i μ ∧ ¬(∀ Y, M.PairMember I i Y L → ∀ k, M.mem k i →
      ∃ t, M.mem t Y ∧ M.mem t μ ∧ (k = t ∨ M.mem k t)) := by
  obtainₛ D,h := ⟪i ∈ μ | ¬ reach_sat_l(μ,L,i)⟫
  exact ⟨D,h⟩

theorem drive_carrier (Q : M.Domain) (sub : ∀ X, M.mem X Q → M.MemberSubset X A)
    (pow : M.IsPowerSetOf P A)
    (step : ∀ X, M.mem X Q → ∃ Y, M.mem Y Q ∧ Jump (M := M) μ V X Y) :
    ∃ F, M.IsSetFunctionFromTo I F P P ∧
      ∀ X Y, M.PairMember I X Y F → M.mem X Q → M.mem Y Q ∧ Jump (M := M) μ V X Y := by
  let φ : BinarySchema 3 :=
    {code := closedₛ next_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let τ : Env M 3 := ⟨Fin.cases μ (Fin.cases V (fun _ => Q)),fun _ => Q⟩
  have sat X Y : φ.denote τ X Y ↔ Next (M := M) μ V Q X Y := readₛ next_sat_l ..
  obtain ⟨F,fn,sel⟩ := ZFC.uniformize_formula_l I C φ τ (X := P) (Y := P) (by
    intro X xp
    by_cases h : M.mem X Q
    · obtain ⟨Y,hy,jump⟩ := step X h
      exact ⟨Y,(pow Y).mpr (sub _ hy),(sat _ _).mpr fun _ => ⟨hy,jump⟩⟩
    · exact ⟨X,xp,(sat _ _).mpr fun q => (h q).elim⟩)
  refine ⟨F,fn,?_⟩
  intro X Y xy hx
  obtain ⟨yq,jump⟩ := (sat _ _).mp (sel _ _ xy) hx
  exact ⟨yq,jump⟩

local notation "IStage" => InternalCond I Kind.full ω μ A R [μ,U,T]

theorem chain_by_growth (meas : Measure M μ U)
    (hw : M.IsOmega ω) (wμ : M.mem ω μ)
    (high : V_d I Γ A) (base : IStage B) (V : M.Domain)
    (grow : ∀ X, IStage X → ∃ Y, IStage Y ∧ Jump (M := M) μ V X Y) :
    ∃ P L, Chain C ω μ U T R A V B P L ∧
      ∀ i X, M.PairMember I i X L → IStage X := by
  have card := (meas.measurable C hw wμ).1
  have reg := (meas.measurable C hw wμ).regular_l I Z
  have tr := v_transitive_l I high
  obtain ⟨D,pow⟩ := ZF.exists_powerSet Z A
  obtain ⟨Q,read⟩ := internal_carrier I Z hw .full μ A R [μ,U,T]
  have sub (X) (hx : M.mem X Q) := (((read _).mp hx).1.external I Z hw tr).1
  obtain ⟨g,graph,ok⟩ := drive_carrier C Q sub pow (V := V) (fun x h => by
    obtain ⟨Y,hy,jump⟩ := grow x ((read _).mp h)
    exact ⟨Y,(read _).mpr hy,jump⟩)
  have bq := (read _).mpr base
  obtain ⟨F,fn,first,step,un⟩ := mc_continuous_l I Z meas.ord pow ((pow B).mpr (sub _ bq)) graph
  let valid (i : M.Domain) := M.mem i μ → ∀ X, M.PairMember I i X F →
      (M.mem X Q ∧ Progress M B V X) ∧
      ∀ k Y, M.mem k i → M.PairMember I k Y F → M.MemberSubset Y X
  have all (i) : valid i := by
    refine member_induction_on_set C (P := valid) meas.ord (progress_bad C μ B V F Q)
      (fun _ h hm => (h hm).elim) ?_ i
    intro j ih jm X jx
    have jo := meas.ord.mem jm
    have earlier k (kj : M.mem k j) := ih k kj (meas.ord.transitive j jm k kj)
    rcases jo.classify Z.1 with empty | ⟨k,_,succ⟩ | limit
    · have eq := fn.1.2 j B X (first j empty jm) jx
      subst X
      exact ⟨⟨bq,fun _ h => h,fun _ _ h => h⟩,fun k _ kj => (empty k kj).elim⟩
    · have kj := succ.predecessor_mem
      obtain ⟨Y,_,ky⟩ := fn.2.2 k (meas.ord.transitive _ jm _ kj)
      obtain ⟨⟨hy,py⟩,below⟩ := earlier k kj Y ky
      obtain ⟨hx,yx,low,_⟩ := ok Y X (step k j Y X succ ky jx) hy
      refine ⟨⟨hx,fun x xb => yx x (py.extendsBase _ xb),
        fun x xv xx => py.agrees _ xv (low x xv xx)⟩,?_⟩
      intro r H rj rh x xh
      apply yx x
      rcases (succ r).mp rj with rk|eq
      · exact below _ _ rk rh _ xh
      · have e := Z.1.eq_of_same_members r k eq
        exact (fn.1.2 k H Y (e ▸ rh) ky) ▸ xh
    obtainₛ f, cut := ⟪F ↾ j⟫ using I
    have ff := cut.isSetFunctionFromTo fn (meas.ord.transitive j jm)
    obtainₛ E,ran := ⟪ranₛ(f)⟫
    have source Y (hy : M.mem Y E) : ∃ k, M.mem k j ∧ M.PairMember I k Y F := by
      obtain ⟨k,ky⟩ := (ran Y).mp hy
      exact ⟨k,(cut.2 k Y).mp ky⟩
    have union : M.IsUnionOf X E := by
      intro x
      rw [un j X limit jx]
      exact ⟨fun ⟨k,Y,kj,ky,xy⟩ => ⟨Y,(ran Y).mpr ⟨k,(cut.2 k Y).mpr ⟨kj,ky⟩⟩,xy⟩,
        fun ⟨Y,ye,xy⟩ => (source _ ye).elim fun k h => ⟨k,Y,h.1,h.2,xy⟩⟩
    have stages Y (ye : M.mem Y E) : IStage Y ∧ Progress M B V Y := by
      obtain ⟨k,kj,ky⟩ := source Y ye
      exact ⟨(read _).mp (earlier k kj Y ky).1.1,(earlier k kj Y ky).1.2⟩
    obtain ⟨k,kj⟩ := limit.2.1
    obtain ⟨Y₀,_,ky₀⟩ := ff.2.2 k kj
    have ye := (ran Y₀).mpr ⟨k,ky₀⟩
    have mono (Y H : M.Domain) (hy : M.mem Y E) (hh : M.mem H E) :
        M.MemberSubset Y H ∨ M.MemberSubset H Y := by
      obtain ⟨m,mj,my⟩ := source _ hy
      obtain ⟨l,lj,lh⟩ := source _ hh
      rcases KP.ordinal_trichotomy_l K (jo.mem mj) (jo.mem lj) with eq|ml|lm
      · have e := fn.1.2 l Y H (eq ▸ my) lh
        exact .inl (fun _ h => e ▸ h)
      · exact .inl ((earlier _ lj _ lh).2 _ _ ml my)
      · exact .inr ((earlier _ mj _ my).2 _ _ lm lh)
    have dir : DirectedFamily M E := by
      refine ⟨⟨Y₀,ye⟩,?_⟩
      intro Y H hy hh
      rcases mono Y H hy hh with yh|hy'
      · exact ⟨H,hh,yh,fun _ h => h⟩
      · exact ⟨Y,hy,fun _ h => h,hy'⟩
    have fe : M.IsSetFunctionFromTo I f j E := ⟨ff.1,ff.2.1,fun k' kj' =>
      (ff.2.2 k' kj').imp fun Y h => ⟨(ran Y).mpr ⟨k',h.2⟩,h.2⟩⟩
    have ej := ZF.ordinal_image_bound_l I Z jo (ZF.exists_inclusionInjection Z I (fun _ h => h))
      fe (fun Y hy => ((ran Y).mp hy).imp fun _ h => ⟨ff.input_mem_of_pairMember h,h⟩)
    have size := small_union (k := .full) C hw wμ reg (strict_of_bound Z card jm ej)
      union (fun Y hy => (stages Y hy).1.2.2)
    have el := InternalCond.directedUnion I Z hw dir union (fun Y hy => (stages Y hy).1) size
    have bx : M.MemberSubset B X :=
      fun y yb => (union y).mpr ⟨Y₀,ye,(stages _ ye).2.extendsBase _ yb⟩
    refine ⟨⟨(read _).mpr el,bx,?_⟩,
      fun k Y kj ky y yy => (un j X limit jx y).mpr ⟨k,Y,kj,ky,yy⟩⟩
    intro y yv yx
    obtain ⟨Y,hY,yy⟩ := (union y).mp yx
    exact (stages _ hY).2.agrees y yv yy
  have inv i X (ix : M.PairMember I i X F) := all i (fn.input_mem_of_pairMember ix) X ix
  have good i X (ix : M.PairMember I i X F) := (read X).mp (inv i X ix).1.1
  exact ⟨D,F,⟨fn,fun i X ix => ⟨⟨(good i X ix).1.external I Z hw tr,(good i X ix).2⟩,(inv i X ix).1.2⟩,
    fun i j X Y ij ix jy => (inv _ _ jy).2 _ _ ij ix,
    fun i j X Y succ ix jy => (ok _ _ (step i j X Y succ ix jy) (inv i X ix).1.1).2,un⟩,good⟩

variable (c : Chain C ω μ U T R A V B P L)
include c

theorem Chain.internal_reach (mo : M.IsOrdinal μ) (jx : M.PairMember I i X L) :
    ∀ k, M.mem k i → ∃ t, M.mem t X ∧ M.mem t μ ∧ (k = t ∨ M.mem k t) := by
  let prop (j : M.Domain) := ∀ Y, M.PairMember I j Y L → ∀ k, M.mem k j →
    ∃ t, M.mem t Y ∧ M.mem t μ ∧ (k = t ∨ M.mem k t)
  suffices h : prop i from h X jx
  refine member_induction_on_set C (P := prop) mo (reach_bad C μ L)
    (fun _ h _ ix => (h (c.fn.input_mem_of_pairMember ix)).elim) ?_ i
  intro j ih Y jy k kj
  have jm := c.fn.input_mem_of_pairMember jy
  have km := mo.transitive _ jm _ kj
  obtain ⟨H,_,kh⟩ := c.fn.2.2 k km
  obtain ⟨l,lk⟩ := KP.exists_successor K k
  have below : l = j ∨ M.mem l j := by
    rcases KP.ordinal_trichotomy_l K (KP.successor_isOrdinal K (mo.mem km) lk)
        (mo.mem jm) with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    rcases (lk j).mp gt with jk|eq
    · exact (KP.mem_irrefl_d K j ((mo.mem jm).transitive _ kj _ jk)).elim
    · exact (KP.mem_irrefl_d K j ((Z.1.eq_of_same_members j k eq).symm ▸ kj)).elim
  have lm : M.mem l μ := below.elim (fun eq => eq.symm ▸ jm) (mo.transitive _ jm _)
  obtain ⟨D,_,ld⟩ := c.fn.2.2 l lm
  obtain ⟨s,sm,sd,bd⟩ := (c.jumps _ _ _ _ lk kh ld).2.2
  have sy : M.mem s Y := by
    rcases below with eq|lj
    · exact (c.fn.1.2 j D Y (eq ▸ ld) jy) ▸ sd
    · exact c.increasing _ _ _ _ lj ld jy s sd
  refine ⟨s,sy,sm,?_⟩
  rcases KP.ordinal_trichotomy_l K (mo.mem km) (mo.mem sm) with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  obtain ⟨t,th,tm,st⟩ := ih k kj H kh s gt
  have ts := bd t th tm
  rcases st with eq|st
  · exact (KP.mem_irrefl_d K s (eq.symm ▸ ts)).elim
  · exact (KP.mem_irrefl_d K s ((mo.mem sm).transitive _ ts _ st)).elim

/-- A countable chunk of a suitable stage that pins the trace height
of every intermediate set, so that a small Skolem hull can be used. -/
theorem Chain.internal_stationary
    (hw : M.IsOmega ω) (wμ : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    {S : M.Domain} (st : Oc_stationary_d μ S) (cf : ∀ i, M.mem i S → M.IsCofinality I ω i) :
    ∃ i X E, M.mem i S ∧ M.PairMember I i X L ∧ M.MemberSubset E X ∧
      M.CardinalLessOrEqual I E ω ∧
      ∀ Y, M.MemberSubset E Y → M.MemberSubset Y X → UltimateL.Seed.TraceUnion (D := M) Y μ i := by
  obtain ⟨D,cl,closed⟩ := c.club C hw wμ reg
  obtain ⟨i,si,id⟩ := st.2 D cl
  obtain ⟨lim,ub⟩ := closed i id
  obtain ⟨X,_,ix⟩ := c.fn.2.2 i (st.1 i si)
  obtain ⟨A,⟨_,ai,un⟩,aw⟩ := (ZF.cf_omega_countable_l I Z hw).mp (cf i si)
  let φ : BinarySchema 1 := {code := closedₛ over_m (.bound 2) (.bound 1) .newest}
  let τ : Env M 1 := ⟨fun _ => μ,fun _ => μ⟩
  have rd k t : φ.denote τ k t ↔ M.mem k t ∧ M.mem t μ := by rfl
  obtain ⟨f,fn,sel⟩ := ZFC.uniformize_formula_l I C φ τ (X := A) (Y := X) (by
    intro k ka
    obtain ⟨l,li,kl⟩ := lim.2.2 k (ai k ka)
    obtain ⟨t,tx,tm,lt⟩ := c.internal_reach C reg.isCardinal.1 ix l li
    refine ⟨t,tx,(rd _ _).mpr ⟨?_,tm⟩⟩
    rcases lt with eq|lt
    · exact eq ▸ kl
    · exact (reg.isCardinal.1.mem tm).transitive _ lt _ kl)
  obtainₛ E, ran := ⟪ranₛ(f)⟫ via fn
  have fe : M.IsSetFunctionFromTo I f A E := ⟨fn.1,fn.2.1,fun k ka =>
    (fn.2.2 k ka).imp fun y h => ⟨(ran y).mpr ⟨k,h.2⟩,h.2⟩⟩
  have small := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K) aw fe
    (fun y hy => ((ran y).mp hy).imp fun _ h => ⟨fn.input_mem_of_pairMember h,h⟩)
  refine ⟨i,X,E,si,ix,?_,small,fun Y ey yx k => ⟨fun ki => ?_,?_⟩⟩
  · intro y ye
    obtain ⟨j,jy⟩ := (ran y).mp ye
    exact fn.output_mem_of_pairMember jy
  · obtain ⟨l,la,kl⟩ := (un k).mp ki
    obtain ⟨t,_,lt⟩ := fn.2.2 l la
    obtain ⟨lt',tm⟩ := (rd l t).mp (sel _ _ lt)
    exact ⟨t,ey _ ((ran t).mpr ⟨l,lt⟩),tm,(reg.isCardinal.1.mem tm).transitive _ lt' _ kl⟩
  · rintro ⟨t,ty,tm,kt⟩
    exact lim.1.transitive _ (ub X ix t (yx _ ty) tm) _ kt

omit c in
/-- Countable re-hulling. The fixed rank is supplied by the *older*
condition, so this is deliberately not an end extension of B. -/
theorem std_hit {δ S : M.Domain} {names : List M.Domain}
    (meas : Measure M μ U)
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (wμ : M.mem ω μ)
    (lt : M.mem ρ μ) (rank : V_d I ρ V)
    (high : V_d I Γ A) (lim : M.IsLimitOrdinal Γ)
    (rel : M.IsSetRelationOn I R A) (wo : M.IsSetCodedWellOrder I R A)
    (vt : M.MemberSubset V T)
    (wδ : M.mem ω δ) (d : M.IsCardinal I δ)
    (base : XCond I .countable ω δ (ord(R)) A names B)
    (mb : M.mem μ B) (ub : M.mem U B) (tb : M.mem T B)
    (st : Oc_stationary_d μ S) (cf : ∀ i, M.mem i S → M.IsCofinality I ω i) :
    ∃ H i, XCond I .countable ω δ (ord(R)) A names H ∧ Progress M B V H ∧
      M.mem i S ∧ UltimateL.Seed.TraceUnion (D := M) H μ i := by
  have full : Stage B := by
    refine ⟨base.1,?_,strict_of_bound Z (meas.measurable C hw wμ).1 wμ base.2.2⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have std' := std_of_numerals Z.1 std
  have grow (X) (hx : IStage X) : ∃ Y, IStage Y ∧ Jump (M := M) μ V X Y := by
    obtain ⟨Y,hy,jump⟩ := meas.grow C hw std wμ lt rank high lim rel wo vt
      ((internalCond_iff I Z hw std' lim high rel _ _ _).mp hx)
    exact ⟨Y,(internalCond_iff I Z hw std' lim high rel _ _ _).mpr hy,jump⟩
  obtain ⟨P,L,ch,_⟩ := chain_by_growth C meas hw wμ high
    ((internalCond_iff I Z hw std' lim high rel _ _ _).mpr full) V grow
  obtain ⟨i,X,E,si,ix,ex,small,tr⟩ := ch.internal_stationary C hw wμ
    ((meas.measurable C hw wμ).regular_l I Z) st cf
  obtain ⟨stage,bx⟩ := ch.stages i X ix
  obtain ⟨D,H,un,dcl,bh,eh,hh⟩ := dcl_hull C hw std wδ d high lim rel wo base
    (Y := E) small (fun _ he => stage.1.1 _ (ex _ he))
  have hx := dcl.minimal stage.1 (fun z zd => ((un z).mp zd).elim
    (bx.extendsBase z) (ex z))
  exact ⟨H,i,hh,⟨bh,fun z zv zh => bx.agrees z zv (hx z zh)⟩,si,tr H eh hx⟩

end UltimateL.MeasureStep

namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M}
    {x X Y d ρ η μ V B H : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
variable (data : a.Data (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
    (sc : Intro.SupercompactAt (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a.delta)

include data sc in
theorem std_prepare (std : Omega_std_d a.omega)
    (hx : a.HighCond I X) (rd : M.mem ρ a.delta) (ex : M.mem η X) (ed : M.mem η a.delta) :
    ∃ Y μ U, a.HighCond I Y ∧ EndExt M a.delta (V_d I) Y X ∧ M.mem μ Y ∧ M.mem U Y ∧
      M.mem μ a.delta ∧ M.mem ρ μ ∧ M.mem η μ ∧ M.mem a.omega μ ∧ Measure M μ U := by
  have hw := data.towerData.omega
  have dt := delta_theta C data
  have rt := data.thetaRegular.isCardinal.1.transitive _ dt _ rd
  obtain ⟨Y,hy,yx,s,sy,ss,rs⟩ := lemma_2_12_native C std data (inaccessible C sc).2.1
    (ZF.v_ordinal_mem_l I Z data.middleRank rt) hx
  have dy := hy.2.1 a.delta (by simp [Parameters.highNames])
  obtain ⟨d,dy',dd,bd⟩ := bound_in_model Z hy.1 (v_transitive_l I data.highRank) data.regular
    data.regular.isLimitOrdinal data.above dy sy ((data.measureData.space s).mp ss).2
  have wy := omega_named Z data.highRank hw
    (v_transitive_l I data.highRank _ (hy.1.1 _ dy) _ data.above) hy.1
  obtain ⟨b,by',bd',below⟩ := bound_two C data dy' (yx.1 _ ex) dd ed
  obtain ⟨t,ty,td,upper⟩ := bound_two C data by' wy bd' data.above
  have lim := (add_omega_limit I Z hw data.thetaRegular.isCardinal.1 data.highSum).2
  obtain ⟨μ,U,my,uy,md,tm,h⟩ := old_measure Z (rank_window Z data.highRank lim) hy.1 ty dy
    (higher C sc dt data.thetaRegular.isLimitOrdinal td)
  obtain ⟨bm,wm⟩ := upper μ md tm
  obtain ⟨dm,em⟩ := below μ md bm
  exact ⟨Y,μ,U,hy,yx,my,uy,md,h.ord.transitive _ dm _ (bd ρ rs rd),em,wm,h⟩

include data sc in
/-- The countable branch of Claim 2.17.2: construction of the extension in
the dense labelling set, for arbitrary ground x and an old cover of it. -/
theorem std_can_label (std : Omega_std_d a.omega) (count : a.kind = .countable) :
    UltimateL.Seed.CanLabel a I := by
  intro x X _ hx cv
  have hw := data.towerData.omega
  have ord := data.regular.isCardinal.1
  obtain ⟨ρ,cut⟩ := cut_exists K a.delta X
  have rd := hx.2.2.cut_mem Z data.regular data.above cut
  obtain ⟨V,rv⟩ := ZF.v_exists_l I Z (ord.mem rd)
  obtain ⟨s,η,f,i,st,ex,fx,enum,ie,edge⟩ := old_enumeration C data hx cv
  obtain ⟨Y,μ,U,hy,yx,my,uy,md,rm,em,wm,meas⟩ :=
    std_prepare C data sc std hx rd ex enum.2.1
  obtain ⟨W,_,_,p⟩ := (Parameters.Data.posets C data).2
  have dt := delta_theta C data
  have tr := v_transitive_l I data.middleRank
  have mt := tr _ (ZF.v_ordinal_mem_l I Z data.middleRank dt) _ md
  have tm := theta_mem C data hy
  have wy := omega_named Z data.highRank hw
    (v_transitive_l I data.highRank _ (hy.1.1 _ my) _ wm) hy.1
  obtain ⟨L,hL⟩ := make_split Z C (rank_window Z data.middleRank data.thetaRegular.isLimitOrdinal)
    hw wm mt em ((meas.measurable C hw wm).regular_l I Z)
  obtain ⟨S,sy,slice⟩ :=
    old_split Z data.highRank p.limit hy.1 tm wy my (yx.1 _ ex) hL
  obtain ⟨B,ib,station,cf⟩ := slice.2.1 i ie
  have vt := tr _ (ZF.v_mem_l I Z rv data.middleRank (data.thetaRegular.isCardinal.1.transitive
    _ dt _ rd))
  have y : XCond I .countable a.omega a.delta (fun x y => Rd_entry_d x y W) a.high
      a.highNames Y := ⟨hy.1.agree p.agrees,hy.2.1,by rw [← count]; exact hy.2.2⟩
  obtain ⟨H,u,high,progress,ub,trace⟩ :=
    std_hit C meas hw std wm rm rv data.highRank p.limit p.coded p.well vt data.above
      data.regular.isCardinal y my uy tm station (fun a ha => (cof_true Z hw a).mp (cf a ha))
  have hH : a.HighCond I H := ⟨high.1.agree (fun x hx y hy => (p.agrees x hx y hy).symm),
    high.2.1,by rw [count]; exact high.2.2⟩
  have endext : EndExt M a.delta (V_d I) H X := by
    refine ⟨fun z zx => progress.extendsBase _ (yx.1 _ zx),?_⟩
    intro z low zh
    exact yx.2 _ low (progress.agrees _ ((cut.low_iff Z ord rv z).mp low) zh)
  have et := tr _ mt _ em
  have bt := (entry_inside tr slice.1 ib).2
  have un : UltimateL.Seed.UniqueSlice (D := M) S := by
    rintro t j k ⟨b,jb,tb⟩ ⟨d,kd,td⟩
    exact slice.2.2 _ _ _ _ jb kd _ tb td
  exact ⟨H,hH,endext,μ,progress.extendsBase _ my,md,S,progress.extendsBase _ sy,slice.1,
    f,progress.extendsBase _ (yx.1 _ fx),enum.1,η,et,s,st,u,tr _ bt _ ub,i,tr _ et _ ie,
    B,bt,un,fn0_of_function_l K enum.2.2.1.1,trace,ib,ub,edge⟩

end UltimateL.MeasureStep
