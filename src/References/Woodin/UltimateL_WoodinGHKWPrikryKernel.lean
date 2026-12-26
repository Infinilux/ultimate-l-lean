import UltimateL_WoodinGHKWPrikry
import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd

/-! Choice-free kernel construction for direct decision. Instead of picking
witness upper parts or coding ordinal derivatives, take the union of all
internally set-sized, measure-splitting systems avoiding positive stems.
Everywhere in and out of that largest system there are measure-one many
children on the same side. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

set_predicate GhKWChildren / ghKWChildren_m (w U T q) in M using J,Z.1 :=
  ⟪∃ B ∈ U, ∀ d ∈ B, ∃ t ∈ T, fseq_end_sat_l(w,t,q,d)⟫

set_predicate GhKWSafe / ghKWSafe_m (w S U A T) in M using Z :=
  ⟪T ⊆ S ∧ (∀ q ∈ T, q ∉ A) ∧ ∀ q ∈ T, GhKWChildren(w,U,T,q)⟫

set_predicate GhKWKernel / ghKWKernel_m (w S U A V) in M using Z :=
  ⟪∀ q, q ∈ V ↔ ∃ T, GhKWSafe(w,S,U,A,T) ∧ q ∈ T⟫

set_predicate GhKWColorRow / ghKWColorRow_m (w D V q C) in M using J,Z.1 :=
  ⟪∀ d, d ∈ C ↔ d ∈ D ∧ ∃ t, fseq_end_sat_l(w,t,q,d) ∧ (q∈V ↔ t∈V)⟫

theorem gh_kw_kernel_exists (w S U A : M.Domain) :
    ∃ V, GhKWKernel Z w S U A V := by
  obtainₛ V,read := ⟪q ∈ S | ∃ T, GhKWSafe(w,S,U,A,T) ∧ q ∈ T⟫
  exact ⟨V,fun q => (read q).trans ⟨And.right,fun h => by
    obtain ⟨T,t,qt⟩ := h
    exact ⟨t.1 q qt,T,t,qt⟩⟩⟩

theorem gh_kw_kernel_safe {w S U A V : M.Domain} (ker : GhKWKernel Z w S U A V) :
    GhKWSafe Z w S U A V := by
  constructor
  · intro q qv
    obtain ⟨T,t,qt⟩ := (ker q).mp qv
    exact t.1 q qt
  constructor
  · intro q qv
    obtain ⟨T,t,qt⟩ := (ker q).mp qv
    exact t.2.1 q qt
  · intro q qv
    obtain ⟨T,t,qt⟩ := (ker q).mp qv
    obtain ⟨B,bu,kids⟩ := t.2.2 q qt
    refine ⟨B,bu,fun d db => ?_⟩
    obtain ⟨r,rt,edge⟩ := kids d db
    exact ⟨r,(ker r).mpr ⟨T,t,rt⟩,edge⟩

theorem gh_kw_kernel_absorbs {w S U A V q : M.Domain} (ker : GhKWKernel Z w S U A V)
    (qs : M.mem q S) (no : ¬M.mem q A) (kid : GhKWChildren Z w U V q) : M.mem q V := by
  have safe := gh_kw_kernel_safe Z ker
  obtainₛ W,read := ⟪r ∈ S | r∈V ∨ r=q⟫
  have vw : M.MemberSubset V W := fun r rv => (read r).mpr ⟨safe.1 r rv,.inl rv⟩
  have qw : M.mem q W := (read q).mpr ⟨qs,.inr rfl⟩
  apply (ker q).mpr
  refine ⟨W,⟨fun r rw => ((read r).mp rw).1,?_,?_⟩,qw⟩
  · intro r rw
    exact ((read r).mp rw).2.elim (safe.2.1 r) (fun eq => eq.symm ▸ no)
  · intro r rw
    have children : GhKWChildren Z w U V r :=
      ((read r).mp rw).2.elim (safe.2.2 r) (fun eq => eq.symm ▸ kid)
    obtain ⟨B,bu,kids⟩ := children
    refine ⟨B,bu,fun d db => ?_⟩
    obtain ⟨t,tv,edge⟩ := kids d db
    exact ⟨t,vw t tv,edge⟩

theorem gh_kw_color_row (w D V q : M.Domain) : ∃ C, GhKWColorRow Z w D V q C := by
  obtainₛ C,read := ⟪d ∈ D | ∃ t, fseq_end_sat_l(w,t,q,d) ∧ (q∈V ↔ t∈V)⟫ using J
  exact ⟨C,read⟩

theorem gh_kw_color_large {w D S U A V q C : M.Domain}
    (hw : M.IsOmega w) (word : Fseq_space_d J w D S) (u : Maximal_d (ℳ:=M) D U)
    (ker : GhKWKernel Z w S U A V) (pos : ∀ s, M.mem s A → GhKWChildren Z w U A s)
    (qs : M.mem q S) (color : GhKWColorRow Z w D V q C) : M.mem C U := by
  have safe := gh_kw_kernel_safe Z ker
  have cd : M.MemberSubset C D := fun d dc => ((color d).mp dc).1
  by_cases v : M.mem q V
  · obtain ⟨B,bu,kids⟩ := safe.2.2 q v
    apply u.1.2.2.1 B C bu _ cd
    intro d db
    obtain ⟨r,rv,ed⟩ := kids d db
    exact (color d).mpr ⟨u.1.1 B bu d db,r,ed,⟨fun _ => rv,fun _ => v⟩⟩
  by_cases a : M.mem q A
  · obtain ⟨B,bu,kids⟩ := pos q a
    apply u.1.2.2.1 B C bu _ cd
    intro d db
    obtain ⟨r,ra,ed⟩ := kids d db
    exact (color d).mpr ⟨u.1.1 B bu d db,r,ed,⟨fun h => (v h).elim,fun h => (safe.2.1 r h ra).elim⟩⟩
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ E,comp := ⟪d ∈ D | d∉C⟫
  apply (maximal_decides_d K pow u cd comp).resolve_right
  intro eu
  apply v (gh_kw_kernel_absorbs Z ker qs a ⟨E,eu,?_⟩)
  intro d de
  obtain ⟨dd,neg⟩ := (comp d).mp de
  obtain ⟨n,nw,f⟩ := (word q).mp qs
  obtain ⟨_,t,_,_,end'⟩ := ZF.fseq_end_exists_l J Z hw nw f dd
  exact ⟨t,Classical.byContradiction (fun tv => neg ((color d).mpr
    ⟨dd,t,end',⟨fun h => (v h).elim,fun h => (tv h).elim⟩⟩)),end'⟩

#print axioms gh_kw_kernel_safe
#print axioms gh_kw_kernel_absorbs
#print axioms gh_kw_color_large
end UltimateL.Intro.RankMarker
