import UltimateL_WoodinGHCutMeasure
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # Complete diffuse towers in the model containing the cut

The full measure can be pushed through any family of words separated
by every nonempty prefix. The empty prefix is deliberately excluded
from the nonprincipality conclusion. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ p Y V f U : M.Domain}

set_predicate GhMarginal / ghMarginal_m (ω p V n A) in M :=
  ⟪Rq_project_at_d(p,n,ω,A,V) ∧ ∃ X, Rq_words_d(n,p,X) ∧ ∀ B ∈ A, B ⊆ X⟫

include Z in
theorem gh_marginal_unique {n A B : M.Domain} (a : GhMarginal (M := M) ω p V n A)
    (b : GhMarginal (M := M) ω p V n B) : A = B := by
  obtain ⟨⟨X,R,wx,wr,u⟩,X',wx',ax⟩ := a
  obtain ⟨⟨L,S,wl,ws,v⟩,L',wl',bl⟩ := b
  obtain rfl := Z.1.eq_of_same_members X X' fun x => (wx x).trans (wx' x).symm
  obtain rfl := Z.1.eq_of_same_members X L fun x => (wx x).trans (wl x).symm
  obtain rfl := Z.1.eq_of_same_members X L' fun x => (wx x).trans (wl' x).symm
  obtain rfl := Z.1.eq_of_same_members R S fun x => (wr x).trans (ws x).symm
  apply Z.1.eq_of_same_members
  intro D
  by_cases sub : M.MemberSubset D X
  · obtain ⟨E,h,de⟩ := u D sub
    obtain ⟨F,h',df⟩ := v D sub
    obtain rfl := Z.1.eq_of_same_members E F fun x => (h x).trans (h' x).symm
    exact de.trans df.symm
  · exact iff_of_false (fun da => sub (ax D da)) (fun db => sub (bl D db))

variable (hw : M.IsOmega ω) (words : Rq_words_d ω p Y)
    (ultra : Maximal_d (ℳ := M) κ U) (np : Ed_nonprincipal_d (M := M) U)
    (complete : Ed_complete_d κ κ U)
    (fn : Fn0_d κ Y f) (push : Ed_push_d κ Y U f V)
    (sep : ∀ i j b c n r, Rd_entry_d i b f → Rd_entry_d j c f →
      M.mem n ω → (∃ z, M.mem z n) → Fn0_d n p r → M.MemberSubset r b → M.MemberSubset r c → i = j)

include Z words ultra np push sep in
theorem gh_nonprincipal_marginal {n A : M.Domain} (nw : M.mem n ω) (ne : ∃ z, M.mem z n)
    (row : GhMarginal (M := M) ω p V n A) : Ed_nonprincipal_d (M := M) A := by
  intro r S sing sa
  obtain ⟨⟨X,Y',wx,wy,law⟩,X',wx',ax⟩ := row
  obtain rfl := Z.1.eq_of_same_members X X' fun x => (wx x).trans (wx' x).symm
  obtain rfl := Z.1.eq_of_same_members Y Y' fun x => (words x).trans (wy x).symm
  by_cases rx : M.mem r X
  · obtain ⟨E,read,ev⟩ := law S (fun y hy => ((sing y).mp hy).symm ▸ rx)
    obtain ⟨_,B,bu,pull⟩ := (push E).mp (ev.mp sa)
    have hit i (hi : M.mem i B) : ∃ b, Rd_entry_d i b f ∧ M.MemberSubset r b := by
      obtain ⟨_,b,be,ib⟩ := (pull i).mp hi
      obtain ⟨_,s,ss,sb⟩ := (read b).mp be
      exact ⟨b,ib,((sing s).mp ss) ▸ sb⟩
    obtain ⟨i,hi⟩ := ultra.2.1 B bu
    obtain ⟨b,ib,rb⟩ := hit i hi
    refine np i B (fun j => ⟨?_,fun eq => eq.symm ▸ hi⟩) bu
    intro hj
    obtain ⟨c,jc,rc⟩ := hit j hj
    exact sep _ _ _ _ _ _ jc ib nw ne ((wx r).mp rx) rc rb
  · exact rx (by exact ax S sa r ((sing r).mpr rfl))

include Z hw words in
theorem gh_project_rows (maxi : Maximal_d (ℳ := M) Y V) (comp : Ed_complete_d κ Y V) :
    ∃ D N, Fn0_d ω D N ∧ ∀ n A, Rd_entry_d n A N ↔ M.mem n ω ∧
      GhMarginal (M := M) ω p V n A ∧ ∃ X, Rq_words_d n p X ∧
        Maximal_d (ℳ := M) X A ∧ Ed_complete_d κ X A := by
  obtain ⟨G,space⟩ := ZF.fseq_space_exists_l J Z hw p
  obtainₛ P,pow := ⟪𝒫(G)⟫
  obtainₛ D,dom := ⟪𝒫(P)⟫
  have make n (nw : M.mem n ω) : ∃ A, M.mem A D ∧ GhMarginal (M := M) ω p V n A ∧
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X A ∧ Ed_complete_d κ X A := by
    obtain ⟨X,xx⟩ := ZF.exists_functionSpace Z J n p
    have wx := (rq_words_l Z).mpr xx
    have yy := (rq_words_l Z).mp words
    obtain ⟨t,ft,read⟩ := rq_prefix_map_l Z ((hw.isOrdinal K).transitive.memberSubset nw) xx yy
    obtain ⟨A,pa,ma⟩ := ed_push_measure_l Z maxi ft
    have proj := (rq_project_iff_push_l Z xx yy ma.1 read).mpr pa
    have ad : M.mem A D := (dom A).mpr fun E he => (pow E).mpr fun a ha =>
      (space a).mpr ⟨n,nw,(xx a).mp (ma.1.1 E he a ha)⟩
    exact ⟨A,ad,⟨proj,X,wx,ma.1.1⟩,X,wx,ma,ed_push_complete_l Z maxi.1 ft pa comp⟩
  obtainₛ (point) N,nf,law := ⟪n ∈ ω ↦ A ∈ D | GhMarginal(ω,p,V,n,A)⟫ using J
  case unique => exact fun _ _ _ _ a b => gh_marginal_unique Z a b
  case bound =>
    intro n A nw h
    obtain ⟨B,bd,k,_⟩ := make n nw
    exact (gh_marginal_unique Z k h) ▸ bd
  refine ⟨D,N,fn0_of_function_l K nf,fun n A => ⟨?_,fun h => (law n A).mpr ⟨h.1,h.2.1⟩⟩⟩
  intro na
  obtain ⟨nw,h⟩ := (law n A).mp na
  obtain ⟨B,_,k,ok⟩ := make n nw
  exact ⟨nw,h,(gh_marginal_unique Z k h) ▸ ok⟩


/-- A tower at all internal lengths, including the empty word, together
with an actual complete lift on full words. -/
def GhDiffuse (ω p κ N : M.Domain) : Prop :=
  (∃ D, Fn0_d ω D N) ∧ Nonempty (GhFullTowerLift ω p N κ) ∧
  Td_coherent_tower_d p N ∧ Rq_thread_complete_d ω p N ∧
  ∀ n A, Rd_entry_d n A N → (∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X A ∧
    Ed_complete_d κ X A) ∧ ((∃ z, M.mem z n) → Ed_nonprincipal_d A)

include Z hw words ultra np complete fn sep in
theorem gh_diffuse_of_words (wk : M.mem ω κ) :
    ∃ N, GhDiffuse (M := M) ω p κ N := by
  obtain ⟨V,push',maxi⟩ := ed_push_measure_l Z ultra fn
  have comp := ed_push_complete_l Z ultra.1 fn push' complete
  obtain ⟨D,N,fN,law⟩ := gh_project_rows Z hw words maxi comp
  let lift : GhFullTowerLift ω p N κ :=
    ⟨Y,V,words,maxi,comp,fun n A na => ((law n A).mp na).2.1.1⟩
  have small n A (na : Rd_entry_d n A N) := (hw.isOrdinal K).transitive.memberSubset ((law n A).mp na).1
  refine ⟨N,⟨D,fN⟩,⟨lift⟩,gh_full_measure_gives_coherence Z small lift,
    gh_full_measure_gives_joint_thread Z wk lift ?_,?_⟩
  · intro n A na
    obtain ⟨_,_,X,wx,u,_⟩ := (law n A).mp na
    exact ⟨X,wx,u⟩
  · intro n A na
    obtain ⟨nw,row,ok⟩ := (law n A).mp na
    exact ⟨ok,fun ne => gh_nonprincipal_marginal Z words ultra np push' sep nw ne row⟩

set_predicate GhConstantWord / ghConstantWord_m (ω Y a b) in M :=
  ⟪b ∈ Y ∧ ∀ i y, rd_entry0_sat_l(i,y,b) ↔ i ∈ ω ∧ Formula.satisfies_extensionalEq_iff_eq(y,a)⟫

include Z hw ultra np complete in
theorem gh_diffuse_diagonal (wk : M.mem ω κ) :
    ∃ N, GhDiffuse (M := M) ω κ κ N := by
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z J ω κ
  obtainₛ (point) t,ft,read := ⟪a ∈ κ ↦ b ∈ Y | GhConstantWord(ω,Y,a,b)⟫ using J
  case value =>
    intro a ha
    obtain ⟨b,bf,law⟩ := fn0_constant_l K (A := ω) ha
    have by' := (space b).mpr (fn0_function_l K bf)
    refine ⟨b,by',⟨by',law⟩,?_⟩
    rintro c ⟨cy,law'⟩
    apply bf.ext_l Z.1 (fn0_of_function_l K ((space c).mp cy))
    exact fun i hi => ⟨a,(law i a).mpr ⟨hi,rfl⟩,(law' i a).mpr ⟨hi,rfl⟩⟩
  refine gh_diffuse_of_words Z hw ((rq_words_l Z).mpr space) ultra np complete
    (fn0_of_function_l K ft) ?_ wk
  intro i j b c n r ib jc _ ne rf rb rc
  obtain ⟨z,hz⟩ := ne
  obtain ⟨y,_,zy⟩ := rf.2.1 z hz
  obtain ⟨q,pair,qr⟩ := zy
  have yi := ((((read i b).mp ib).2.2 z y).mp ⟨q,pair,rb q qr⟩).2
  have yj := ((((read j c).mp jc).2.2 z y).mp ⟨q,pair,rc q qr⟩).2
  exact yi.symm.trans yj

variable (d : RankCut Z) (C : (d.model Z).Models ZFC)

/- No partition principle is used for this HOD-side existence result.
Specifying the support of each section of a given tree is a separate
requirement. -/
include Z hw in
theorem gh_diffuse_above {τ μ : M.Domain} (pc : Wd_proper_d (pairs C))
    (ot : M.IsOrdinal τ) (om : M.IsOrdinal μ) (td : M.mem τ d.α) (md : M.mem μ d.α) :
    ∃ κ N, M.IsOrdinal κ ∧ M.mem κ d.α ∧ M.mem ω κ ∧ M.mem τ κ ∧ M.mem μ κ ∧
      GhDiffuse (M := M) ω κ κ N := by
  obtain ⟨κ,U,ok,kd,wk,tk,mk,_,u,nonp,comp⟩ := gh_nonprincipal_above Z d C hw pc ot om td md
  obtain ⟨N,h⟩ := gh_diffuse_diagonal Z hw u nonp comp wk
  exact ⟨κ,N,ok,kd,wk,tk,mk,h⟩

#print axioms gh_marginal_unique
#print axioms gh_nonprincipal_marginal
#print axioms gh_project_rows
#print axioms gh_diffuse_of_words
#print axioms gh_diffuse_diagonal
#print axioms gh_diffuse_above
end UltimateL.Intro.RankMarker
