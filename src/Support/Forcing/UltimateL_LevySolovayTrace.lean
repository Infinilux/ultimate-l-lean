import UltimateL_RelativeTrace
import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRows

/-! # Ground traces of new highly complete ultrafilters
A ground table selects one split old subset for each splitting
condition. Completeness of the actual new ultrafilter supplies one
ground point agreeing with every selected decision. This rules out
splitting below an accepted condition and makes the entire trace a
ground set, rather than only an externally specified predicate. -/

namespace UltimateL.Sealing.LevySolovay
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate LSPos / lsPos_m (B R z b τ p A) in M :=
  ⟪∃ s, check_sat_l(b,A,s) ∧ mem_force_sat_l(B,R,z,p,s,τ)⟫

private set_predicate LSNeg / lsNeg_m (B R z b τ p A) in M :=
  ⟪∃ s, check_sat_l(b,A,s) ∧ ∀ q, below_sat_l(B,R,z,q,p) → ¬ mem_force_sat_l(B,R,z,q,s,τ)⟫

private set_predicate LSSplit / lsSplit_m (B R z b τ p A) in M :=
  ⟪(∃ q, below_sat_l(B,R,z,q,p) ∧ LSPos(B,R,z,b,τ,q,A)) ∧
    ∃ r, below_sat_l(B,R,z,r,p) ∧ LSNeg(B,R,z,b,τ,r,A)⟫

private set_predicate LSSelect / lsSelect_m (B R z b τ Pow p A) in M :=
  ⟪(∃ A' ∈ Pow, LSSplit(B,R,z,b,τ,p,A')) → LSSplit(B,R,z,b,τ,p,A)⟫

private set_predicate LSSettled / lsSettled_m (B R z b τ Pow p) in M :=
  ⟪∀ A ∈ Pow, LSPos(B,R,z,b,τ,p,A) ∨ LSNeg(B,R,z,b,τ,p,A)⟫

private set_predicate LSOpposite / lsOpposite_m (B R z b τ x p A) in M :=
  ⟪(x ∈ A ∧ LSNeg(B,R,z,b,τ,p,A)) ∨ (x ∉ A ∧ LSPos(B,R,z,b,τ,p,A))⟫

variable {B R z b D κ μ k : M.Domain} {G : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (g : Generic_d M B R z G)
local_alias "E" => extension_l M Z B R z G
local_alias "ZE" => preserves_zf_l O Z g

include C O in
private theorem splits_of_unsettled {τ Pow p : M.Domain} (hb : M.mem b B)
    (hp : Below_d M B R z p p) (no : ¬ LSSettled B R z b τ Pow p) :
    ∃ A, M.mem A Pow ∧ LSSplit B R z b τ p A := by
  classical
  apply Classical.byContradiction
  intro nv
  apply no
  intro A aPow
  by_cases pp : LSPos B R z b τ p A
  · exact .inl pp
  · apply Or.inr
    obtain ⟨s,cs,_,_⟩ := zf_check_l M Z hb A
    have nn : ¬ Mem_force_d M B R z p s τ := fun m => pp ⟨s,cs,m⟩
    obtain ⟨r,rp,hr⟩ := regular_neg_witness_l (regular_mem_l O s τ) hp.1 hp.2.1 nn
    refine ⟨s,cs,fun q qp mq => ?_⟩
    exact nv ⟨A,aPow,⟨q,qp,s,cs,mq⟩,r,rp,s,cs,hr⟩

include O g in
private theorem not_mem_of_neg (e : FullMap M E)
    (checks : ∀ x s, Check_d M b x s → Qval_d M B R z G s (e.map x))
    {τ : M.Domain} {V : E.Domain} (tv : Qval_d M B R z G τ V)
    {q A : M.Domain} (gq : G q) (n : LSNeg B R z b τ q A) : ¬ E.mem (e.map A) V := by
  rintro aV
  obtain ⟨s,cs,ns⟩ := n
  obtain ⟨p,gp,ps⟩ := (qval_mem_forcing_l O Z g (checks A s cs) tv).mpr aV
  obtain ⟨r,gr,rq,rp⟩ := g.directed q p gq gp
  have hr := g.proper r gr
  exact ns r ⟨hr.1,hr.2,rq⟩ ((regular_mem_l O s τ).1 p r (g.proper p gp).1 ⟨hr.1,hr.2,rp⟩ ps)

omit O g in
private theorem split_table {τ Pow : M.Domain} (pow : M.IsPowerSetOf Pow D) :
    ∃ F, M.IsSetFunctionFromTo I F B Pow ∧
      ∀ p A, Entry_d M p A F → (∃ A', M.mem A' Pow ∧ LSSplit B R z b τ p A') →
        LSSplit B R z b τ p A := by
  classical
  let ρ : Env M 6 := ⟨fun i => [B,R,z,b,τ,Pow].get i,fun _ => b⟩
  let φ : BinarySchema 6 := {code := closedₛ
    (lsSelect_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest)}
  have read p A : φ.denote ρ p A ↔ LSSelect B R z b τ Pow p A :=
    lsSelect_sat_l Z.1 ((ρ.push p).push A) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 1) .newest
  obtain ⟨F,fn,law⟩ := ZFC.uniformize_formula_l I C φ ρ (X := B) (Y := Pow) (by
    intro p _
    by_cases h : ∃ A', M.mem A' Pow ∧ LSSplit B R z b τ p A'
    · obtain ⟨A,aP,s⟩ := h
      exact ⟨A,aP,(read p A).mpr (fun _ => s)⟩
    · exact ⟨D,(pow D).mpr (fun _ m => m),(read p D).mpr (fun absurd => (h absurd).elim)⟩)
  exact ⟨F,fn,fun p A pa => (read p A).mp (law p A pa)⟩


include O g in
private theorem point_agrees (e : FullMap M E) {V : E.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := E) (e.map D) V)
    (complete : Ed_complete_d (e.map κ) (e.map D) V) (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo I k B μ) {F Pow : M.Domain}
    (pow : M.IsPowerSetOf Pow D) (fn : M.IsSetFunctionFromTo I F B Pow) :
    ∃ x, M.mem x D ∧ ∀ p A, Entry_d M p A F → (M.mem x A ↔ E.mem (e.map A) V) := by
  classical
  have hZF := ZE
  have ext := ZE.1
  let J := kp_pair_l (ZF.modelsKP ZE)
  have fnE := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    e.map e.inj e.full fn
  let B' := e.map B
  let D' := e.map D
  let Q' := e.map Pow
  let F' := e.map F
  obtainₛ P, epow := ⟪𝒫(D')⟫
  obtainₛ L, fnL, law := ⟪p ∈ B' ↦ Y ∈ V | ∃ A ∈ Q', entry_sat_l(p,A,F') ∧
    ((A ∈ V ∧ Y = A) ∨ (A ∉ V ∧ ∀ x, x ∈ Y ↔ x ∈ D' ∧ x ∉ A))⟫ using J
  case total =>
    intro p hp
    obtain ⟨A,aQ,pa⟩ := fnE.2.2 p hp
    obtain ⟨a,ap,rfl⟩ := (e.full Pow A).mp aQ
    let A' := e.map a
    have sub : E.MemberSubset A' D' :=
      (image_subset_iff_l e.map e.inj e.full).mpr ((pow a).mp ap)
    by_cases aV : E.mem A' V
    · exact ⟨A',A',aQ,pa,.inl ⟨aV,rfl⟩⟩
    · obtainₛ Y,spec := ⟪x ∈ D' | x ∉ A'⟫
      exact ⟨Y,A',aQ,pa,.inr ⟨aV,spec⟩⟩
  case unique =>
    rintro p _ X Y ⟨A,_,pa,hX⟩ ⟨A',_,pa',hY⟩
    cases fnE.1.2 p A A' pa pa'
    rcases hX with ⟨AV,rfl⟩ | ⟨no,sX⟩ <;> rcases hY with ⟨AV',rfl⟩ | ⟨no',sY⟩
    · rfl
    · exact (no' AV).elim
    · exact (no AV').elim
    · exact ZE.1.eq_of_same_members X Y (fun x => (sX x).trans (sY x).symm)
  case bound =>
    rintro p Y _ ⟨A,aQ,_,⟨av,rfl⟩ | ⟨no,spec⟩⟩
    · exact av
    · obtain ⟨a,ap,rfl⟩ := (e.full Pow A).mp aQ
      have sub := (image_subset_iff_l e.map e.inj e.full).mpr ((pow a).mp ap)
      exact (FilterZF.maximal_decides_d (ZF.modelsKP ZE) epow ultra sub spec).resolve_left no
  have sizeE := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    e.map e.inj e.full size
  obtain ⟨X,xV,subset⟩ := sm_inter_l ZE ultra.1.2.1 complete (e.mem.mpr hμ) sizeE fnL
  obtain ⟨x,hx⟩ := ultra.2.1 X xV
  obtain ⟨x,xd,rfl⟩ := (e.full D x).mp (ultra.1.1 X xV x hx)
  refine ⟨x,xd,fun p A pa => ?_⟩
  have paE := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1 p A F).mp pa
  have pB := e.mem.mpr (fn.input_mem_of_pairMember pa)
  obtain ⟨Y,_,py⟩ := fnL.2.2 (e.map p) pB
  have xY := subset (e.map p) pB Y py (e.map x) hx
  obtain ⟨A',_,pa',hY⟩ := ((law (e.map p) Y).mp py).2
  cases fnE.1.2 (e.map p) (e.map A) A' paE pa'
  rcases hY with ⟨av,rfl⟩ | ⟨no,spec⟩
  · exact ⟨fun _ => av,fun _ => e.mem.mp xY⟩
  · exact ⟨fun xa => False.elim (((spec _).mp xY).2 (e.mem.mpr xa)),fun v => (no v).elim⟩

include O g in
/-- Converse of the ground-trace part of Lévy–Solovay. The actual new
ultrafilter need not be assumed to come from the ground. The strictly
smaller bound on the forcing carrier is used on the *new* complete
ultrafilter, not on a hypothesized old measure. -/
theorem ground_trace (e : FullMap M E) (hb : G b)
    (checks : ∀ x s, Check_d M b x s → Qval_d M B R z G s (e.map x))
    {V : E.Domain} (ultra : FilterZF.Maximal_d (ℳ := E) (e.map D) V)
    (complete : Ed_complete_d (e.map κ) (e.map D) V) (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo I k B μ) :
    ∃ U, ∀ A, M.mem A U ↔ E.mem (e.map A) V := by
  classical
  have hZF := Z
  have hExt := Z.1
  obtain ⟨τ,_,tv⟩ := value_name_l V
  obtainₛ Pow,pow := ⟪𝒫(D)⟫
  have powBound A (av : E.mem (e.map A) V) : M.mem A Pow :=
    (pow A).mpr ((image_subset_iff_l e.map e.inj e.full).mp (ultra.1.1 (e.map A) av))
  have pos q A (gq : G q) (qq : LSPos B R z b τ q A) : E.mem (e.map A) V := by
    obtain ⟨s,cs,sτ⟩ := qq
    exact (qval_mem_forcing_l O Z g (checks A s cs) tv).mp ⟨q,gq,sτ⟩
  obtain ⟨F,fn,choice⟩ := split_table C (τ := τ) pow
  obtain ⟨x,_,fix⟩ := point_agrees C O g e ultra complete hμ size pow fn
  obtainₛ S, spec := ⟪q ∈ B | LSSettled(B,R,z,b,τ,Pow,q) ∨
    ∃ p ∈ B, ∃ A ∈ Pow, entry_sat_l(p,A,F) ∧ LSOpposite(B,R,z,b,τ,x,q,A)⟫
  have hd : Dense_d M B R z (fun q => M.mem q S) b := by
    intro p pb
    by_cases settle : LSSettled B R z b τ Pow p
    · exact ⟨p,below_refl_l O pb.1 pb.2.1,(spec p).mpr ⟨pb.1,.inl settle⟩⟩
    · have split := splits_of_unsettled C O (g.proper b hb).1
        (below_refl_l O pb.1 pb.2.1) settle
      obtain ⟨A,aPow,pa⟩ := fn.2.2 p pb.1
      obtain ⟨⟨q,qp,qpos⟩,r,rp,rneg⟩ := choice p A pa split
      by_cases xa : M.mem x A
      · exact ⟨r,rp,(spec r).mpr ⟨rp.1,.inr ⟨p,pb.1,A,aPow,pa,.inl ⟨xa,rneg⟩⟩⟩⟩
      · exact ⟨q,qp,(spec q).mpr ⟨qp.1,.inr ⟨p,pb.1,A,aPow,pa,.inr ⟨xa,qpos⟩⟩⟩⟩
  obtain ⟨p,gp,ps⟩ := g.meets b hb S hd
  have settled : LSSettled B R z b τ Pow p := by
    rcases ((spec p).mp ps).2 with yes | ⟨q,_,A,_,qa,h⟩
    · exact yes
    · rcases h with ⟨xa,neg⟩ | ⟨nx,pos'⟩
      · exact (not_mem_of_neg C O g e checks tv gp neg ((fix q A qa).mp xa)).elim
      · exact (nx ((fix q A qa).mpr (pos p A gp pos'))).elim
  obtainₛ U, us := ⟪A ∈ Pow | LSPos(B,R,z,b,τ,p,A)⟫
  refine ⟨U,fun A => ⟨fun au => pos p A gp ((us A).mp au).2,?_⟩⟩
  intro av
  have aPow := powBound A av
  rcases settled A aPow with pp | pn
  · exact (us A).mpr ⟨aPow,pp⟩
  · exact (not_mem_of_neg C O g e checks tv gp pn av).elim


include O g in
private theorem trace_ultra (e : FullMap M E) {U : M.Domain} {V : E.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := E) (e.map D) V)
    (trace : ∀ A, M.mem A U ↔ E.mem (e.map A) V) :
    FilterZF.Maximal_d (ℳ := M) D U := by
  have hZF := Z
  have ext := Z.1
  have subImage {A A' : M.Domain} :
      E.MemberSubset (e.map A) (e.map A') ↔ M.MemberSubset A A' :=
    image_subset_iff_l e.map e.inj e.full
  have bound A (au : M.mem A U) := subImage.mp (ultra.1.1 (e.map A) ((trace A).mp au))
  have Dtop : M.mem D U := (trace D).mpr ultra.1.2.1
  have proper : FilterZF.Proper_d (ℳ := M) U := by
    intro A hA
    obtain ⟨x,hx⟩ := ultra.2.1 (e.map A) ((trace A).mp hA)
    obtain ⟨y,hy,_⟩ := (e.full A x).mp hx
    exact ⟨y,hy⟩
  refine FilterZF.maximal_of_decides_d (ZF.modelsKP Z)
    ⟨bound,Dtop,?_,?_⟩ proper ?_
  · intro A K aU ab bD
    exact (trace K).mpr (ultra.1.2.2.1 (e.map A) (e.map K) ((trace A).mp aU)
      (subImage.mpr ab) (subImage.mpr bD))
  · intro A K aU bU
    obtainₛ X, spec := ⟪x ∈ A | x ∈ K⟫
    obtain ⟨Y,yV,ya,yb⟩ := ultra.1.2.2.2 (e.map A) (e.map K) ((trace A).mp aU) ((trace K).mp bU)
    have YX : E.MemberSubset Y (e.map X) := by
      intro y hy
      obtain ⟨x,xa,rfl⟩ := (e.full A y).mp (ya y hy)
      exact e.mem.mpr ((spec x).mpr ⟨xa,e.mem.mp (yb _ hy)⟩)
    exact ⟨X,(trace X).mpr (ultra.1.2.2.1 Y (e.map X) yV YX
      (subImage.mpr (fun x hx => bound A aU x ((spec x).mp hx).1))),
      fun x hx => ((spec x).mp hx).1,fun x hx => ((spec x).mp hx).2⟩
  · intro A K ad comp
    let D' := e.map D
    have zfE := ZE
    obtainₛ P, pow := ⟪𝒫(D')⟫
    have compE (y : E.Domain) :
        E.mem y (e.map K) ↔ E.mem y (e.map D) ∧ ¬ E.mem y (e.map A) := by
      constructor
      · intro hy
        obtain ⟨x,xb,rfl⟩ := (e.full K y).mp hy
        obtain ⟨xd,na⟩ := (comp x).mp xb
        exact ⟨e.mem.mpr xd,fun xa => na (e.mem.mp xa)⟩
      · rintro ⟨hy,na⟩
        obtain ⟨x,xd,rfl⟩ := (e.full D y).mp hy
        exact e.mem.mpr ((comp x).mpr ⟨xd,fun xa => na (e.mem.mpr xa)⟩)
    exact (FilterZF.maximal_decides_d (ZF.modelsKP ZE) pow ultra (subImage.mpr ad) compE).imp
      (trace A).mpr (trace K).mpr

include O g in
private theorem trace_complete (e : FullMap M E) {U : M.Domain} {V : E.Domain}
    (complete : Ed_complete_d (e.map κ) (e.map D) V)
    (trace : ∀ A, M.mem A U ↔ E.mem (e.map A) V) :
    Ed_complete_d κ D U := by
  have hZF := Z
  have ext := Z.1
  intro d hd F fn
  have ff := fn0_function_l (ZF.modelsKP Z) fn
  have ef := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    e.map e.inj e.full ff
  have grow : E.MemberSubset (e.map U) V := by
    intro x hx
    obtain ⟨A,au,rfl⟩ := (e.full U x).mp hx
    exact (trace A).mp au
  obtain ⟨Y,yV,spec⟩ := complete (e.map d) (e.mem.mpr hd) (e.map F)
    ((fn0_of_function_l (ZF.modelsKP ZE) ef).mono_target_l grow)
  obtainₛ X, xs := ⟪x ∈ D | Ed_all_d(d,U,F,x)⟫
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1
  have same (x : M.Domain) :
      Ed_all_d d U F x ↔ Ed_all_d (e.map d) V (e.map F) (e.map x) := by
    constructor
    · intro all i id A aV ia
      obtain ⟨i,hi,rfl⟩ := (e.full d i).mp id
      obtain ⟨a,_,rfl⟩ := (e.full U A).mp (ef.output_mem_of_pairMember ia)
      have edge := (ent i a F).mpr ia
      exact e.mem.mpr (all i hi a (ff.output_mem_of_pairMember edge) edge)
    · intro all i hi A au ia
      exact e.mem.mp (all (e.map i) (e.mem.mpr hi) (e.map A) ((trace A).mp au) ((ent i A F).mp ia))
  have eq : e.map X = Y := ZE.1.eq_of_same_members _ _ (fun y => by
    constructor
    · intro hy
      obtain ⟨x,xX,rfl⟩ := (e.full X y).mp hy
      exact (spec _).mpr ⟨e.mem.mpr ((xs x).mp xX).1,(same x).mp ((xs x).mp xX).2⟩
    · intro hy
      obtain ⟨x,xd,rfl⟩ := (e.full D y).mp ((spec y).mp hy).1
      exact e.mem.mpr ((xs x).mpr ⟨xd,(same x).mpr ((spec _).mp hy).2⟩))
  exact ⟨X,(trace X).mpr (eq.symm ▸ yV),xs⟩

include O g in
/-- Lévy–Solovay restriction and renewal for arbitrary checked carriers:
every sufficiently complete new ultrafilter is exactly the filter
generated by its actual complete ground ultrafilter. -/
theorem restriction_renewal (e : FullMap M E) (hb : G b)
    (checks : ∀ x s, Check_d M b x s → Qval_d M B R z G s (e.map x))
    {V : E.Domain} (ultra : FilterZF.Maximal_d (ℳ := E) (e.map D) V)
    (complete : Ed_complete_d (e.map κ) (e.map D) V) (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo I k B μ) :
    ∃ U, FilterZF.Maximal_d (ℳ := M) D U ∧ Ed_complete_d κ D U ∧
      (∀ A, M.mem A U ↔ E.mem (e.map A) V) ∧
      (∀ X, E.mem X V ↔ E.MemberSubset X (e.map D) ∧
        ∃ A, M.mem A U ∧ E.MemberSubset (e.map A) X) := by
  obtain ⟨U,trace⟩ := ground_trace C O g e hb checks ultra complete hμ size
  have uultra := trace_ultra C O g e ultra trace
  have ucomplete := trace_complete C O g e complete trace
  obtain ⟨W,wultra,_,basis,_⟩ := sm_complete_l C O g hb e.inj e.full checks hμ size uultra ucomplete
  have WV : E.MemberSubset W V := by
    intro X wx
    obtain ⟨sub,A,au,ax⟩ := (basis X).mp wx
    exact ultra.1.2.2.1 (e.map A) X ((trace A).mp au) ax sub
  have VW := wultra.2.2 V ultra.1 ultra.2.1 WV
  exact ⟨U,uultra,ucomplete,trace,fun X => ⟨fun v => (basis X).mp (VW X v),
    fun h => WV X ((basis X).mpr h)⟩⟩

#print axioms ground_trace
#print axioms restriction_renewal

end UltimateL.Sealing.LevySolovay
