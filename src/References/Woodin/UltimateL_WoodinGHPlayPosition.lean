import UltimateL_WoodinGHLegalStep

/-! Local positions remember an ordinal label and two prefixes.
The branch and decoder are existential witnesses, so they need
not be chosen simultaneously over all samples. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)
variable {θ H t l z j o J₀ p K₀ : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (idx : Fseq_space_d J w w I)
variable {M₀ J₁ J₂ T₀ U₀ σ η : M.Domain}

set_predicate GhPlayBranch / ghPlayBranch_m (w P Q T x y) in M :=
  ⟪Fn0_d(w,w,x) ∧ Fn0_d(w,P,y) ∧ ∀ n ∈ w, ∀ s v, Fn0_d(n,w,s) → s ⊆ x →
    Fn0_d(n,P,v) → v ⊆ y → ∃ r ∈ T, Fn0_d(n,Q,r) ∧ Td_zip_d(s,v,r)⟫

set_predicate GhSupply / ghSupply_m (w P L S F) in M using Z.1 :=
  ⟪∀ n ∈ w, ∀ m ∈ w, Formula.satisfies_isSuccessor_iff(m,n) →
    ∀ t W, Fn0_d(n,w,t) → GhPoolEntry(w,P,m,W) → (∃ r ∈ S, rd_entry0_sat_l(r,W,L)) →
      ∃ u, Fn0_d(m,w,u) ∧ t ⊆ u ∧ rd_entry0_sat_l(u,W,F)⟫

set_option maxHeartbeats 1800000 in
set_predicate GhAtRow / ghAtRow_m (w P Q T κ θ I L S x n V a) in M using Z, Z.1 :=
  ⟪∃ E F C t, Fn0_d(I,E,F) ∧ GhSupply(w,P,L,S,F) ∧ GhWilsonRanks(w,P,Q,T,x,F,κ,θ,C) ∧
    Fn0_d(n,w,t) ∧ rd_entry0_sat_l(t,V,F) ∧ rd_entry0_sat_l(t,a,C) ∧
    GhLegalHistory(w,P,Q,T,x,F,n,t)⟫

set_predicate GhPosition / ghPosition_m (w P Q T κ θ I L S x y n s v V a) in M using Z, Z.1 :=
  ⟪GhPlayBranch(w,P,Q,T,x,y) ∧ s ⊆ x ∧ v ⊆ y ∧ GhAtRow(w,P,Q,T,κ,θ,I,L,S,x,n,V,a)⟫

include Z hw in
theorem gh_supply (inj : M.IsSetInjectionFromTo J J₀ E w)
    (image : ∀ r W, M.mem r S → Rd_entry_d r W L → M.mem W E)
    (decode : ∀ t n V, M.mem n w → Fn0_d n w t →
      GhRequested (M := M) w P E J₀ n t V → Rd_entry_d t V F) :
    GhSupply (M := M) w P L S F := by
  rintro n nw m mw suc t W tf row ⟨r,rs,rw⟩
  have we := image r W rs rw
  obtain ⟨i,iw,wi⟩ := inj.1.2.2 W we
  obtain ⟨u,uf,tu,ni⟩ := gh_play_append Z ((hw.isOrdinal K).mem nw) suc tf iw
  refine ⟨u,uf,tu,decode u m W mw uf ⟨we,row,?_⟩⟩
  intro j _ sj
  have eq : n = j := by
    rcases (sj n).mp suc.predecessor_mem with nj|e
    · rcases (suc j).mp sj.predecessor_mem with jh|k
      · exact (KP.mem_irrefl_d K n (((hw.isOrdinal K).mem nw).transitive j jh n nj)).elim
      · exact (Z.1.eq_of_same_members j n k).symm
    · exact Z.1.eq_of_same_members n j e
  exact ⟨i,eq ▸ ni,wi⟩

include Z hw nw mw suc in
theorem gh_position_next (pos : GhPosition (M := M) w P Q T κ θ I L S x y n s v V a)
    (row : GhPoolEntry (M := M) w P m W) (code : ∃ r, M.mem r S ∧ Rd_entry_d r W L)
    (proj : Rq_project_at_d P n m V W)
    (tf : Fn0_d m w t) (tx : M.MemberSubset t x) (uy : M.MemberSubset u y)
    (active : GhActive (M := M) m P Q T t W) :
    ∃ b, GhPosition (M := M) w P Q T κ θ I L S x y m t u W b ∧
      GhLabelDrop (M := M) n m P κ V W a b := by
  obtain ⟨branch,_,_,E,F,C,r,ff,ready,⟨all,drop⟩,rf,rv,ra,legal⟩ := pos
  obtain ⟨l,lf,rl,lw⟩ := ready n nw m mw suc r W rf row code
  have good := gh_legal_step Z hw nw suc ff rf lf rl rv lw legal proj tf tx active
  obtain ⟨b,_,lb⟩ := all m mw l lf
  exact ⟨b,⟨branch,tx,uy,E,F,C,l,ff,ready,⟨all,drop⟩,lf,lw,lb,good⟩,
    drop n m r l V W a b mw suc rf lf rl rv lw ra lb good⟩

#print axioms gh_supply
#print axioms gh_position_next
end UltimateL.Intro.RankMarker
