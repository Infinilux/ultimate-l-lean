import UltimateL_MeasureChain

/-!
# Club many correct heights along the μ-chain

Apply the club-of-closure-points lemma to an internal function
bounding each stage. The reverse inequality is proved from actual
successor growth, independently of the chosen bounding function.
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


variable (c : Chain C ω μ U T R A V B P L)
include c

theorem Chain.reach (wf : WellFounded M.mem) (mo : M.IsOrdinal μ) (jx : M.PairMember I i X L) :
    ∀ k, M.mem k i → ∃ t, M.mem t X ∧ M.mem t μ ∧ (k = t ∨ M.mem k t) := by
  let prop (j : M.Domain) := ∀ Y, M.PairMember I j Y L → ∀ k, M.mem k j →
    ∃ t, M.mem t Y ∧ M.mem t μ ∧ (k = t ∨ M.mem k t)
  suffices h : prop i from h X jx
  refine wf.induction i (C := prop) ?_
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

set_predicate Upper / upper_m (μ L i b) in M :=
  ⟪∀ X, rd_entry0_sat_l(i,X,L) → ∀ t ∈ X, t ∈ μ → t ∈ b⟫

theorem Chain.club (hw : M.IsOmega ω) (wμ : M.mem ω μ) (reg : M.IsRegularCardinal I μ) :
    ∃ D, Oc_club_d μ D ∧ ∀ i, M.mem i D → M.IsLimitOrdinal i ∧
      ∀ X, M.PairMember I i X L → ∀ t, M.mem t X → M.mem t μ → M.mem t i := by
  let φ : BinarySchema 2 := {code := closedₛ upper_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let τ : Env M 2 := ⟨Fin.cases μ (fun _ => L),fun _ => L⟩
  have rd i b : φ.denote τ i b ↔ Upper (M := M) μ L i b := readₛ upper_sat_l Z.1 ..
  obtain ⟨F,fn,sel⟩ := ZFC.uniformize_formula_l I C φ τ (X := μ) (Y := μ) (by
    intro i im
    obtain ⟨X,_,ix⟩ := c.fn.2.2 i im
    obtain ⟨ν,nμ,e,sm⟩ := ZF.ordinal_small_bound_l I Z reg.isCardinal.1 (c.stages _ _ ix).1.2.2
    obtain ⟨u,um,bd⟩ := mh_trace_bound_l Z reg nμ sm
    obtain ⟨b,bm,ub⟩ := reg.isLimitOrdinal.2.2 u um
    refine ⟨b,bm,(rd i b).mpr ?_⟩
    intro Y iy t ty tm
    have eq := c.fn.1.2 i Y X iy ix
    rcases bd t (eq ▸ ty) tm with et|tu
    · exact et.symm ▸ ub
    · exact (reg.isCardinal.1.mem bm).transitive _ ub _ tu)
  obtain ⟨D,cl,why⟩ := oc_fn_club_l I Z hw wμ reg (fn0_of_function_l K fn)
  refine ⟨D,cl,fun i id => ?_⟩
  obtain ⟨im,lim,closed⟩ := (why i).mp id
  refine ⟨lim,fun X ix t tx tm => ?_⟩
  obtain ⟨k,Y,ki,ky,ty⟩ := (c.limit i X lim ix t).mp tx
  obtain ⟨b,_,kb⟩ := fn.2.2 k (reg.isCardinal.1.transitive _ im _ ki)
  exact lim.1.transitive _ (closed k b ki kb) _ ((rd _ _).mp (sel k b kb) Y ky t ty tm)

set_predicate Over / over_m (μ k t) in M := ⟪k ∈ t ∧ t ∈ μ⟫

/-- A countable chunk of a suitable stage that pins the trace height
of every intermediate set, so that a small Skolem hull can be used. -/
theorem Chain.stationary (wf : WellFounded M.mem)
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
    obtain ⟨t,tx,tm,lt⟩ := c.reach C wf reg.isCardinal.1 ix l li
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
theorem hit {δ S : M.Domain} {names : List M.Domain}
    (wf : WellFounded M.mem) (meas : Measure M μ U)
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
  obtain ⟨P,L,ch⟩ := chain C wf meas hw std wμ lt rank high lim rel wo vt full
  obtain ⟨i,X,E,si,ix,ex,small,tr⟩ := ch.stationary C wf hw wμ
    ((meas.measurable C hw wμ).regular_l I Z) st cf
  obtain ⟨stage,bx⟩ := ch.stages i X ix
  obtain ⟨D,H,un,dcl,bh,eh,hh⟩ := dcl_hull C hw std wδ d high lim rel wo base
    (Y := E) small (fun _ he => stage.1.1 _ (ex _ he))
  have hx := dcl.minimal stage.1 (fun z zd => ((un z).mp zd).elim
    (bx.extendsBase z) (ex z))
  exact ⟨H,i,hh,⟨bh,fun z zv zh => bx.agrees z zv (hx z zh)⟩,si,tr H eh hx⟩

end UltimateL.MeasureStep
