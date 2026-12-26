import UltimateL_WoodinGHWoodinProductLos
import YesMetaZFC.SetTheory.Filter.Countable

/-! # Countable completeness fixes the actual natural numbers in the HOD product

A natural-valued internal section is a.e. constant. This is not the
meta-level claim that every function into the standard naturals is constant:
the argument uses an actual ω-indexed family of complement sets in the object
model (even when its ω is externally nonstandard). -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F w : M.Domain}

include Z in
theorem constant_section (x : M.Domain) (h : ∀ i p, Rd_entry_d i p F → Hb_d p x) :
    ∃ s : Section I F, ∀ i : Index I, val s i = x := by
  obtainₛ A,sing := ⟪{x}⟫
  have xx := (sing x).mpr rfl
  obtainₛ g,gf,r := ⟪I ↦ x⟫ using J via xx
  let s : Section I F := ⟨A,g,fn0_of_function_l K gf,fun i p y ip iy => ((r i y).mp iy).2.symm ▸ h i p ip⟩
  exact ⟨s,fun i => ((r _ _).mp (val_entry s i)).2⟩

include Z in
theorem constant_ordinal {x : M.Domain} (ox : M.IsOrdinal x) :
    ∃ s : Section I F, ∀ i : Index I, val s i = x :=
  constant_section Z x fun _ p _ => ha_ordinal_l Z false p ox

include Z in
/-- A nonconstant internal name for a natural would, coordinate by
coordinate, avoid the entire internal ω, violating countable completeness. -/
theorem nat_constant (hw : M.IsOmega w) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (f : Section I F) (h : Large I U (fun i => M.mem (val f i) w)) :
    ∃ n, M.mem n w ∧ Large I U (fun i => val f i = n) := by
  obtain ⟨A,au,range⟩ := h
  apply Classical.byContradiction
  intro miss
  obtainₛ E,ef,er := ⟪n ∈ w ↦ B ∈ U | ∀ i, i ∈ B ↔ i ∈ A ∧ ¬rd_entry0_sat_l(i,n,f.graph)⟫ using J
  case total =>
    intro n _
    obtainₛ B,b := ⟪i ∈ A | ¬rd_entry0_sat_l(i,n,f.graph)⟫
    exact ⟨B,b⟩
  case unique =>
    exact fun _ _ B C b c => Z.1.eq_of_same_members B C (fun i => (b i).trans (c i).symm)
  case bound =>
    intro n B nw b
    obtainₛ N,nr := ⟪i ∈ I | rd_entry0_sat_l(i,n,f.graph)⟫
    obtainₛ D,dr := ⟪i ∈ I | i ∉ N⟫
    obtainₛ Q,pow := ⟪𝒫(I)⟫
    rcases maximal_decides_d K pow u (fun i hi => ((nr i).mp hi).1) dr with nu | du
    · exact (miss ⟨n,nw,N,nu,fun i h => value_eq Z f ((nr i.val).mp h).2⟩).elim
    · obtain ⟨S,su,sa,sd⟩ := u.1.2.2.2 A D au du
      exact u.1.2.2.1 S B su (fun i h => (b i).mpr ⟨sa i h,fun g =>
        ((dr i).mp (sd i h)).2 ((nr i).mpr ⟨u.1.1 S su i h,g⟩)⟩)
        (fun i hi => u.1.1 A au i ((b i).mp hi).1)
  obtain ⟨v,vi,common⟩ := cc E (fn0_of_function_l K ef)
  let i : Index I := ⟨v,vi⟩
  obtain ⟨zero,_,zw⟩ := hw.1.1
  obtain ⟨C,_,zc⟩ := ef.2.2 zero zw
  have va := ((((er zero C).mp zc).2 v).mp (common zero C zw zc)).1
  have vn := range i va
  obtain ⟨D,_,nd⟩ := ef.2.2 (val f i) vn
  exact (((((er (val f i) D).mp nd).2 v).mp (common (val f i) D vn nd)).2 (val_entry f i))

/-- The element representing the common ω has exactly the constant
natural labels as members, including for nonstandard object models. -/
theorem omega_members (hw : M.IsOmega w) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) :
    ∃ W : Section I F, (∀ i : Index I, val W i = w) ∧
      ∀ x : (model Z u.1 F).Domain,
        (model Z u.1 F).mem x (germ u.1 W) ↔
          ∃ n, M.mem n w ∧ ∃ s : Section I F, (∀ i : Index I, val s i = n) ∧ x = germ u.1 s := by
  obtain ⟨W,wc⟩ := constant_ordinal (I:=I) (F:=F) Z (hw.isOrdinal K)
  refine ⟨W,wc,fun x => Quotient.inductionOn x (fun f => ?_)⟩
  change (model Z u.1 F).mem (germ u.1 f) (germ u.1 W) ↔ _
  constructor
  · intro xw
    obtain ⟨n,nw,ae⟩ := nat_constant Z hw u cc f (large_mono ((read_mem Z u.1 f W).mp xw) fun i h => wc i ▸ h)
    obtain ⟨s,r⟩ := constant_ordinal (I:=I) (F:=F) Z ((hw.isOrdinal K).mem nw)
    exact ⟨n,nw,s,r,Quotient.sound (s := germRel u.1 F) (large_mono ae (fun i h => h.trans (r i).symm))⟩
  · rintro ⟨n,nw,s,r,eq⟩
    change germ u.1 f = germ u.1 s at eq
    rw [eq]
    exact (read_mem Z u.1 s W).mpr ⟨I,u.1.2.1,fun i _ => by change M.mem (val s i) (val W i); rw [r i,wc i]; exact nw⟩

#print axioms nat_constant
#print axioms omega_members
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
