import UltimateL_LevySolovayTrace
import UltimateL_BoundedLevyRows

/-! # The countable row of ground measures is an actual set
The newly extended ultrafilters need not themselves be ground objects.
The checked old power-set envelope lets the extension recover all
their ground traces at once by a single functional Replacement. -/

namespace UltimateL.Sealing.LevySolovay
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate TraceAt / traceAt_m (P F n U) in M :=
  ⟪∃ V, rd_entry0_sat_l(n,V,F) ∧ ∀ A ∈ P, A ∈ U ↔ A ∈ V⟫

/-- An actual row R of checked ground ultrafilters, with every ground
trace and its generating function giving the same actual row F. The
carriers of different V need not agree. -/
def GroundTraceRow {E : Structure.{u}} (e : FullMap M E)
    (w κ D Q : M.Domain) (F R : E.Domain) : Prop :=
  Fn0_d (e.map w) (e.map Q) R ∧
    ∀ n U V, Rd_entry_d (e.map n) (e.map U) R → Rd_entry_d (e.map n) V F →
      (∀ A, M.mem A U ↔ E.mem (e.map A) V) ∧
      ∀ D₀, M.MemberSubset D₀ D → FilterZF.Maximal_d (ℳ := E) (e.map D₀) V →
        Ed_complete_d (e.map κ) (e.map D₀) V →
        FilterZF.Maximal_d (ℳ := M) D₀ U ∧ Ed_complete_d κ D₀ U ∧
          ∀ X, E.mem X V ↔ E.MemberSubset X (e.map D₀) ∧
            ∃ A, M.mem A U ∧ E.MemberSubset (e.map A) X

variable {B S z b : M.Domain} {G : M.Domain → Prop}
variable (O : Cond_order_d M B S z) (g : Generic_d M B S z G)
local_alias "E" => extension_l M Z B S z G
local_alias "ZE" => preserves_zf_l O Z g

include O g in
/-- One internal Replacement chooses the unique checked ground trace
at each index. The original row's value bound Y is an arbitrary set
of the extension, not required to be a check value. Its ultrafilters
may live on varying old carriers below the one old envelope D. -/
theorem ground_trace_rows (e : FullMap M E) (hb : G b)
    (checks : ∀ x s, Check_d M b x s → Qval_d M B S z G s (e.map x))
    {w κ D P Q μ k : M.Domain} (pow : M.IsPowerSetOf P D) (ppow : M.IsPowerSetOf Q P)
    (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k B μ)
    {F Y : E.Domain} (fn : Fn0_d (e.map w) Y F)
    (each : ∀ n, M.mem n w → ∀ V, Rd_entry_d (e.map n) V F →
      ∃ D₀, M.MemberSubset D₀ D ∧ FilterZF.Maximal_d (ℳ := E) (e.map D₀) V ∧
        Ed_complete_d (e.map κ) (e.map D₀) V) :
    ∃ R, GroundTraceRow e w κ D Q F R := by
  have CE := preserves_zfc_l O C g
  let J := kp_pair_l (ZF.modelsKP ZE)
  let ρ : Env E 2 := ⟨fun i => [e.map P,F].get i,fun _ => F⟩
  let φ : BinarySchema 2 := {code := closedₛ (traceAt_m (.bound 2) (.bound 3) (.bound 1) .newest)}
  have read n U : φ.denote ρ n U ↔ TraceAt (e.map P) F n U :=
    traceAt_sat_l ZE.1 ((ρ.push n).push U) (.bound 2) (.bound 3) (.bound 1) .newest
  have memberPow {D₀ : M.Domain} (sub : M.MemberSubset D₀ D) {V : E.Domain}
      (ultra : FilterZF.Maximal_d (ℳ := E) (e.map D₀) V) {A} (aV : E.mem (e.map A) V) :
      M.mem A P := (pow A).mpr (fun x hx => sub x
        ((image_subset_iff_l e.map e.inj e.full).mp (ultra.1.1 _ aV) x hx))
  have recover n (hn : M.mem n w) V (nv : Rd_entry_d (e.map n) V F) : ∃ U,
      M.mem U Q ∧ (∀ A, M.mem A U ↔ E.mem (e.map A) V) := by
    obtain ⟨D₀,dD,ultra,complete⟩ := each n hn V nv
    obtain ⟨U,trace⟩ := ground_trace C O g e hb checks ultra complete hμ size
    exact ⟨U,(ppow U).mpr (fun A au => memberPow dD ultra ((trace A).mp au)),trace⟩
  have aligned {V : E.Domain} {U : M.Domain} (uq : M.mem U Q)
      (vP : ∀ A, E.mem (e.map A) V → M.mem A P)
      (h : ∀ A, E.mem A (e.map P) → (E.mem A (e.map U) ↔ E.mem A V)) :
      ∀ A, M.mem A U ↔ E.mem (e.map A) V := by
    intro A
    refine ⟨fun au => (h _ (e.mem.mpr ((ppow _).mp uq _ au))).mp (e.mem.mpr au),?_⟩
    intro av
    exact e.mem.mp ((h _ (e.mem.mpr (vP A av))).mpr av)
  obtain ⟨R,rf,law⟩ := ZFC.uniformize_formula_l J CE φ ρ (X := e.map w) (Y := e.map Q) (by
    intro n hn
    obtain ⟨V,_,nv⟩ := fn.2.1 n hn
    obtain ⟨n,hn',rfl⟩ := (e.full w n).mp hn
    obtain ⟨U,uq,mark⟩ := recover n hn' V nv
    refine ⟨e.map U,e.mem.mpr uq,(read _ _).mpr ⟨V,nv,?_⟩⟩
    intro A ap
    obtain ⟨A,_,rfl⟩ := (e.full P A).mp ap
    exact e.mem.trans (mark A))
  refine ⟨R,fn0_of_function_l (ZF.modelsKP ZE) rf,fun n U V nu nv => ?_⟩
  have hn := e.mem.mp (fn.bound_l nv).1
  have uq := e.mem.mp (rf.output_mem_of_pairMember nu)
  obtain ⟨D₀,dD,vultra,_⟩ := each n hn V nv
  obtain ⟨V',nv',hV⟩ := (read _ _).mp (law _ _ nu)
  have eq : V' = V := fn.2.2 _ (e.mem.mpr hn) _ (fn.bound_l nv').2 _ (fn.bound_l nv).2 nv' nv
  subst V'
  have exactTrace := aligned uq (fun A av => memberPow dD vultra av) hV
  refine ⟨exactTrace,fun d sub ultra complete => ?_⟩
  obtain ⟨U',old,oldComp,trace,basis⟩ := restriction_renewal C O g e hb checks ultra complete hμ size
  have eq := Z.1.eq_of_same_members U U' (fun A => (exactTrace A).trans (trace A).symm)
  exact eq.symm ▸ ⟨old,oldComp,basis⟩


private set_predicate GeneratedAt / generatedAt_m (R n V) in M :=
  ⟪∃ U, rd_entry0_sat_l(n,U,R) ∧ ∀ X,
    X ∈ V ↔ (∀ x ∈ X, ∃ A ∈ U, x ∈ A) ∧ ∃ A ∈ U, A ⊆ X⟫

/-- Rebuild an actual stage row of filters from an actual row of
checked ground ultrafilters. The carrier is the union of the members
of U (so no separately assembled carrier row is required). -/
theorem generated_rows {N : Structure.{u}} (CN : N.Models ZFC)
    (j : FullMap M N) {w D P Q : M.Domain}
    (pow : M.IsPowerSetOf P D) (ppow : M.IsPowerSetOf Q P)
    {R : N.Domain} (row : Fn0_d (j.map w) (j.map Q) R) :
    ∃ Y L : N.Domain, Fn0_d (j.map w) Y L ∧
      ∀ n U V, Rd_entry_d (j.map n) (j.map U) R → Rd_entry_d (j.map n) V L →
      ∀ D₀, M.mem D₀ U → (∀ A, M.mem A U → M.MemberSubset A D₀) →
      ∀ X, N.mem X V ↔ N.MemberSubset X (j.map D₀) ∧
        ∃ A, M.mem A U ∧ N.MemberSubset (j.map A) X := by
  let hZF := ZFC.models_zf_l CN
  let J := kp_pair_l (ZF.modelsKP hZF)
  let D' := j.map D
  obtainₛ P',pP := ⟪𝒫(D')⟫
  obtainₛ Q',pQ := ⟪𝒫(P')⟫
  let ρ : Env N 1 := ⟨fun _ => R,fun _ => R⟩
  let φ : BinarySchema 1 := {code := closedₛ (generatedAt_m (.bound 2) (.bound 1) .newest)}
  have read n V : φ.denote ρ n V ↔ GeneratedAt R n V :=
    generatedAt_sat_l hZF.1 ((ρ.push n).push V) (.bound 2) (.bound 1) .newest
  have bound {U : N.Domain} (uq : N.mem U (j.map Q)) {A : N.Domain} (aU : N.mem A U) :
      N.MemberSubset A D' := by
    obtain ⟨u,oldUQ,rfl⟩ := (j.full Q U).mp uq
    obtain ⟨a,au,rfl⟩ := (j.full u A).mp aU
    exact (image_subset_iff_l j.map j.inj j.full).mpr ((pow a).mp ((ppow u).mp oldUQ a au))
  obtain ⟨L,lf,law⟩ := ZFC.uniformize_formula_l J CN φ ρ (X := j.map w) (Y := Q') (by
    intro n hn
    obtain ⟨U,uq,nu⟩ := row.2.1 n hn
    obtainₛ V,spec := ⟪X ∈ P' | (∀ x ∈ X, ∃ A ∈ U, x ∈ A) ∧ ∃ A ∈ U, A ⊆ X⟫
    exact ⟨V,(pQ V).mpr (fun X hX => ((spec X).mp hX).1),(read n V).mpr ⟨U,nu,fun X =>
      (spec X).trans ⟨And.right,fun witness => ⟨(pP X).mpr (fun x hx => by
        obtain ⟨A,aU,xA⟩ := witness.1 x hx
        exact bound uq aU x xA),witness⟩⟩⟩⟩)
  refine ⟨Q',L,fn0_of_function_l (ZF.modelsKP hZF) lf,fun n U V nu nv D₀ dU sub X => ?_⟩
  obtain ⟨U',nu',lawU⟩ := (read _ _).mp (law _ _ nv)
  have eq : U' = j.map U := row.2.2 _ (row.bound_l nu).1 _ (row.bound_l nu').2 _
    (row.bound_l nu).2 nu' nu
  subst U'
  have up : (∀ x, N.mem x X → ∃ A, N.mem A (j.map U) ∧ N.mem x A) ↔
      N.MemberSubset X (j.map D₀) := by
    constructor
    · intro all x hx
      obtain ⟨A,au,xa⟩ := all x hx
      obtain ⟨A,au',rfl⟩ := (j.full U A).mp au
      exact (image_subset_iff_l j.map j.inj j.full).mpr (sub A au') x xa
    · exact fun inc x hx => ⟨j.map D₀,j.mem.mpr dU,inc x hx⟩
  exact (lawU X).trans (and_congr up ⟨fun ⟨A,au,ax⟩ => by
    obtain ⟨A,au',rfl⟩ := (j.full U A).mp au
    exact ⟨A,au',ax⟩,fun ⟨A,au,ax⟩ => ⟨j.map A,j.mem.mpr au,ax⟩⟩)

include O g in
private theorem generated_value_complete (e : FullMap M E) (hb : G b)
    (checks : ∀ x s, Check_d M b x s → Qval_d M B S z G s (e.map x))
    {κ D U μ k : M.Domain} (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo I k B μ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d κ D U)
    {V : E.Domain} (formula : ∀ X, E.mem X V ↔ E.MemberSubset X (e.map D) ∧
      ∃ A, M.mem A U ∧ E.MemberSubset (e.map A) X) :
    FilterZF.Maximal_d (ℳ := E) (e.map D) V ∧ Ed_complete_d (e.map κ) (e.map D) V := by
  obtain ⟨V',u,c,basis,_⟩ := sm_complete_l C O g hb e.inj e.full checks hμ size ultra complete
  have eq := ZE.1.eq_of_same_members V V' (fun X => (formula X).trans (basis X).symm)
  exact eq.symm ▸ ⟨u,c⟩

section Collapse
variable {w δ K P S X κ μ k : M.Domain} {G : M.Domain → Prop}
variable (high : Levy Z w δ K P S) (gen : Generic_d M P S P G)
local_alias "L" => extension_l M Z P S P G
local_alias "OL" => Levy.poset Z high
variable (e : FullMap M L) (ground : ∀ x, Gval_d M P S P G x (e.map x))

include high gen ground in
/-- The trace row of an actual countable family of fresh complete
ultrafilters is supported in one proper initial ordinary Lévy stage. -/
theorem capture_ground_trace_rows
    (hw : M.IsOmega w) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ)
    (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k P μ)
    {F Y : L.Domain} (fn : Fn0_d (e.map w) Y F)
    (each : ∀ n, M.mem n w → ∀ V, Rd_entry_d (e.map n) V F →
      ∃ D₀, M.MemberSubset D₀ X ∧ FilterZF.Maximal_d (ℳ := L) (e.map D₀) V ∧
        Ed_complete_d (e.map κ) (e.map D₀) V) :
    ∃ A Q R, M.IsPowerSetOf A X ∧ M.IsPowerSetOf Q A ∧ GroundTraceRow e w κ X Q F R ∧
      Levy.CheckedRows.CapturedRow C (w := w) (δ := δ) (X := Q) e (a := R) := by
  obtain ⟨b,gb⟩ := gen.inhabited
  obtain ⟨e',checks,_,_⟩ := check_map_l OL Z gen gb
  have eq : e' = e.map := funext fun x => (gval_check_map_l OL Z gen gb e' checks x _).mp (ground x)
  subst e'
  obtain ⟨A,aPow⟩ := ZF.exists_powerSet Z X
  obtain ⟨Q,qPow⟩ := ZF.exists_powerSet Z A
  obtain ⟨R,hR⟩ := ground_trace_rows C OL gen e gb checks aPow qPow hμ size fn each
  exact ⟨A,Q,R,aPow,qPow,hR,Levy.CheckedRows.capture_at_inaccessible C high gen e ground hw wδ reg sl hR.1⟩

/-- A genuine bounded-stage renewal. Actual new ultrafilters at a
particular index and their bounded-stage counterparts are generated
from the same old ultrafilter, even when the old carriers vary with
the index. This compares canonical generations, not the sets of
subsets in two forcing extensions. -/
def StageRenewal (F : L.Domain) : Prop :=
  ∃ α, M.mem α δ ∧ ∃ K₀ P₀ S₀, Levy Z w α K₀ P₀ S₀ ∧
    let H := fun p => M.mem p P₀ ∧ G p
    let E₀ := extension_l M Z P₀ S₀ P₀ H
    Generic_d M P₀ S₀ P₀ H ∧
    ∃ (j : FullMap M E₀) (i : FullMap E₀ L),
      (∀ a, Gval_d M P₀ S₀ P₀ H a (j.map a)) ∧ (∀ a, i.map (j.map a) = e.map a) ∧
      ∃ (Q τ : M.Domain) (R₀ Y₀ V₀ : E₀.Domain),
        Qval_d M P₀ S₀ P₀ H τ R₀ ∧ Qval_d M P S P G τ (i.map R₀) ∧
        Fn0_d (j.map w) (j.map Q) R₀ ∧ Fn0_d (j.map w) Y₀ V₀ ∧
        ∀ n U A₀ A, Rd_entry_d (j.map n) (j.map U) R₀ →
          Rd_entry_d (j.map n) A₀ V₀ → Rd_entry_d (e.map n) A F →
          ∃ D₀, M.MemberSubset D₀ X ∧
            FilterZF.Maximal_d (ℳ := M) D₀ U ∧ Ed_complete_d κ D₀ U ∧
            FilterZF.Maximal_d (ℳ := E₀) (j.map D₀) A₀ ∧ Ed_complete_d (j.map κ) (j.map D₀) A₀ ∧
            (∀ T, E₀.mem T A₀ ↔ E₀.MemberSubset T (j.map D₀) ∧
              ∃ B, M.mem B U ∧ E₀.MemberSubset (j.map B) T) ∧
            (∀ T, L.mem T A ↔ L.MemberSubset T (e.map D₀) ∧
              ∃ B, M.mem B U ∧ L.MemberSubset (e.map B) T)

include high gen ground in
/-- In one proper ordinary Lévy stage, the actual captured row of
ground measures gives an actual renewed row. Completeness and the
generator formula are proved uniformly at every index, by the same
checked ground measure used in the full extension. -/
theorem capture_renewed_rows
    (hw : M.IsOmega w) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ)
    (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k P μ)
    {F Y : L.Domain} (fn : Fn0_d (e.map w) Y F)
    (each : ∀ n, M.mem n w → ∀ V, Rd_entry_d (e.map n) V F →
      ∃ D₀, M.MemberSubset D₀ X ∧ FilterZF.Maximal_d (ℳ := L) (e.map D₀) V ∧
        Ed_complete_d (e.map κ) (e.map D₀) V) :
    StageRenewal C (w := w) (δ := δ) (κ := κ) (X := X) e F := by
  obtain ⟨A,Q,R,pow,ppow,marks,captured⟩ :=
    capture_ground_trace_rows C high gen e ground hw wδ reg sl hμ size fn each
  obtain ⟨α,αδ,K₀,P₀,S₀,low,h,j,i,jg,align,τ,row,qs,qbig,frow,imageRow⟩ := captured
  let OS := Levy.poset Z low
  let CS := preserves_zfc_l OS C h
  let ZS := preserves_zf_l OS Z h
  let ZL := preserves_zf_l OL Z gen
  obtain ⟨Y₀,V₀,actual,genRows⟩ := generated_rows CS j pow ppow frow
  have incl : M.MemberSubset P₀ P := by
    have sub := reg.isCardinal.1.transitive α αδ
    intro p pp
    obtain ⟨condition,values⟩ := (low.conditions p).mp pp
    refine (high.conditions p).mpr ⟨⟨⟨condition.1.1,?_⟩,condition.2⟩,?_⟩
    · intro x y ent
      obtain ⟨β,bα,n,nw,code⟩ := (low.positions x).mp (condition.1.2 x y ent).1
      exact ⟨(high.positions x).mpr ⟨β,sub β bα,n,nw,code⟩,sub y (condition.1.2 x y ent).2⟩
    · intro x y ent
      obtain ⟨β,bα,n,nw,code,yβ⟩ := values x y ent
      exact ⟨β,sub β bα,n,nw,code,yβ⟩
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I incl
  obtain ⟨f₀,fi₀⟩ := ZF.exists_compositionInjection Z I fi size
  obtain ⟨p,hp⟩ := h.inhabited
  obtain ⟨j',checks,_,_⟩ := check_map_l OS Z h hp
  have same : j' = j.map := funext fun x => (gval_check_map_l OS Z h hp j' checks x _).mp (jg x)
  subst j'
  refine ⟨α,αδ,K₀,P₀,S₀,low,h,j,i,jg,align,Q,τ,row,Y₀,V₀,qs,imageRow.symm ▸ qbig,frow,actual,?_⟩
  intro n U A₀ B nu nv nb
  have hn := e.mem.mp (fn.bound_l nb).1
  obtain ⟨D₀,dX,bUl,bCo⟩ := each n hn B nb
  have eu : Rd_entry_d (e.map n) (e.map U) R := by
    have moved := (image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP ZS)) ZL.1
      (j.map n) (j.map U) row).mp nu
    rwa [align,align,imageRow] at moved
  obtain ⟨uUl,uCo,formulaB⟩ := (marks.2 n U B eu nb).2 D₀ dX bUl bCo
  have formulaA := genRows n U A₀ nu nv D₀ uUl.1.2.1 uUl.1.1
  obtain ⟨aUl,aCo⟩ := generated_value_complete C OS h j hp checks hμ fi₀ uUl uCo formulaA
  exact ⟨D₀,dX,uUl,uCo,aUl,aCo,formulaA,formulaB⟩

end Collapse

#print axioms ground_trace_rows
#print axioms generated_rows
#print axioms capture_ground_trace_rows
#print axioms capture_renewed_rows

end UltimateL.Sealing.LevySolovay
