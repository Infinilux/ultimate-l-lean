import UltimateL_WoodinGHKWPrikryKernel

/-! Internally defined pointwise meets and canonical same-colour upper
parts for the genuine Prikry forcing. No choice of representatives or
large child rows is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2300000

set_predicate GhKWMeetRow / ghKWMeetRow_m (F G h C) in M using Z.1 :=
  ⟪∀ a, a∈C ↔ ∃ A B, rd_entry0_sat_l(h,A,F) ∧ rd_entry0_sat_l(h,B,G) ∧ a∈A ∧ a∈B⟫

include Z in
theorem gh_kw_row_meet {S D U F G : M.Domain} (u : IsFilter_d (ℳ:=M) D U)
    (f : Fn0_d S U F) (g : Fn0_d S U G) :
    ∃ H, Fn0_d S U H ∧ GhKWThins S H F ∧ GhKWThins S H G ∧
      ∀ h C, Rd_entry_d h C H ↔ M.mem h S ∧ GhKWMeetRow F G h C := by
  obtainₛ (point) H,hf,read := ⟪h ∈ S ↦ C ∈ U | GhKWMeetRow(F,G,h,C)⟫ using J
  case value =>
    intro h hs
    obtain ⟨A,au,ha⟩ := f.2.1 h hs
    obtain ⟨B,bu,hb⟩ := g.2.1 h hs
    obtainₛ C,rr := ⟪v∈A | v∈B⟫
    obtain ⟨W,wu,wa,wb⟩ := u.2.2.2 A B au bu
    have cu := u.2.2.1 W C wu (fun d dw => (rr d).mpr ⟨wa d dw,wb d dw⟩)
      (fun d dC => u.1 A au d ((rr d).mp dC).1)
    have law : GhKWMeetRow F G h C := fun a => (rr a).trans ⟨
      fun m => ⟨A,B,ha,hb,m⟩,fun ⟨A',B',ha',hb',m,n⟩ =>
        ⟨(fn0_function_l K f).1.2 h A' A ha' ha ▸ m,(fn0_function_l K g).1.2 h B' B hb' hb ▸ n⟩⟩
    exact ⟨C,cu,law,fun C' l => Z.1.eq_of_same_members C C' fun d => (law d).trans (l d).symm⟩
  refine ⟨H,fn0_of_function_l K hf,?_,?_,read⟩
  · intro h _ A B ha hb d da
    obtain ⟨c,_,hc,_,dc,_⟩ := (((read h A).mp ha).2 d).mp da
    exact (fn0_function_l K f).1.2 h c B hc hb ▸ dc
  · intro h _ A B ha hb d da
    obtain ⟨_,c,_,hc,_,dc⟩ := (((read h A).mp ha).2 d).mp da
    exact (fn0_function_l K g).1.2 h c B hc hb ▸ dc

set_predicate GhKWColorTable / ghKWColorTable_m (w D S V H) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(H) ∧ ∀ q C, rd_entry0_sat_l(q,C,H) ↔ q∈S ∧ GhKWColorRow(w,D,V,q,C)⟫

theorem gh_kw_color_upper {w D S U A V : M.Domain}
    (hw : M.IsOmega w) (word : Fseq_space_d J w D S) (u : Maximal_d (ℳ:=M) D U)
    (ker : GhKWKernel Z w S U A V) (pos : ∀ s, M.mem s A → GhKWChildren Z w U A s) :
    ∃ H, Fn0_d S U H ∧ GhKWColorTable Z w D S V H := by
  obtainₛ (point) H,f,read := ⟪q ∈ S ↦ C ∈ U | GhKWColorRow(w,D,V,q,C)⟫ using J
  case value =>
    intro q qs
    obtain ⟨C,h⟩ := gh_kw_color_row Z w D V q
    exact ⟨C,gh_kw_color_large Z hw word u ker pos qs h,h,fun C' h' =>
      Z.1.eq_of_same_members C C' fun d => (h d).trans (h' d).symm⟩
  exact ⟨H,fn0_of_function_l K f,f.1.1,read⟩

set_predicate GhKWDirectUpper / ghKWDirectUpper_m (w D S U A F G) in M using Z, Z.1, J :=
  ⟪∃ V H, GhKWKernel(w,S,U,A,V) ∧ GhKWColorTable(w,D,S,V,H) ∧
    Formula.satisfies_isRelation_iff(G) ∧ ∀ h C, rd_entry0_sat_l(h,C,G) ↔ h∈S ∧ GhKWMeetRow(F,H,h,C)⟫

theorem gh_kw_direct_upper_unique {w D S U A F G G' : M.Domain}
    (a : GhKWDirectUpper Z w D S U A F G) (b : GhKWDirectUpper Z w D S U A F G') : G=G' := by
  obtain ⟨V,H,k,h,g,read⟩ := a
  obtain ⟨V',H',k',h',g',rr⟩ := b
  obtain rfl : V=V' := Z.1.eq_of_same_members V V' fun q => (k q).trans (k' q).symm
  obtain rfl : H=H' := h.1.eq_of_pairMember_iff Z.1 h'.1 (fun q C => (h.2 q C).trans (h'.2 q C).symm)
  exact g.eq_of_pairMember_iff Z.1 g' (fun q C => (read q C).trans (rr q C).symm)

theorem gh_kw_canonical_shrink {w D S U A F : M.Domain}
    (hw : M.IsOmega w) (word : Fseq_space_d J w D S) (u : Maximal_d (ℳ:=M) D U)
    (pos : ∀ s, M.mem s A → GhKWChildren Z w U A s) (ff : Fn0_d S U F) :
    ∃ G V, GhKWDirectUpper Z w D S U A F G ∧ Fn0_d S U G ∧ GhKWThins S G F ∧
      GhKWKernel Z w S U A V ∧ ∀ q C d t, Rd_entry_d q C G → M.mem d C →
        Fseq_end_d J w t q d → (M.mem q V ↔ M.mem t V) := by
  obtain ⟨V,k⟩ := gh_kw_kernel_exists Z w S U A
  obtain ⟨H,hf,table⟩ := gh_kw_color_upper Z hw word u k pos
  obtain ⟨G,g,gf,gh,read⟩ := gh_kw_row_meet Z u.1 ff hf
  refine ⟨G,V,⟨V,H,k,table,(fn0_function_l K g).1.1,read⟩,g,gf,k,?_⟩
  intro q C d t qc dc edge
  have qs := (g.bound_l qc).1
  obtain ⟨B,_,qb⟩ := hf.2.1 q qs
  obtain ⟨_,r,e,same⟩ := (((table.2 q B).mp qb).2 d).mp (gh q qs C B qc qb d dc)
  exact fseq_end_rebuild_l J Z.1 e edge ▸ same

#print axioms gh_kw_row_meet
#print axioms gh_kw_canonical_shrink
#print axioms gh_kw_direct_upper_unique
end UltimateL.Intro.RankMarker
