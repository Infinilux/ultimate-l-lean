import UltimateL_WoodinGHLocalNameFinite

/-! Finite instruction records and their actual real matrices. All
packing is performed in the ambient ZF model, not in the taller stage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing LargeCardinal

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLNHeader / ghLNHeader_m (w h t l a b c) in M :=
  ⟪(∃ i ∈ w, num0_sat_l[0] (i) ∧ rd_entry0_sat_l(i,t,h)) ∧
    (∃ i ∈ w, num0_sat_l[1] (i) ∧ rd_entry0_sat_l(i,l,h)) ∧
    (∃ i ∈ w, num0_sat_l[2] (i) ∧ rd_entry0_sat_l(i,a,h)) ∧
    (∃ i ∈ w, num0_sat_l[3] (i) ∧ rd_entry0_sat_l(i,b,h)) ∧
    (∃ i ∈ w, num0_sat_l[4] (i) ∧ rd_entry0_sat_l(i,c,h))⟫

variable {w R f g : M.Domain}

include Z in
theorem gh_ln_write_digit (real : Baire_d J w R) {h i a : M.Domain}
    (hr : M.mem h R) (iw : M.mem i w) (aw : M.mem a w) :
    ∃ v, M.mem v R ∧ Rd_entry_d i a v ∧ ∀ j b, j ≠ i → Rd_entry_d j b h → Rd_entry_d j b v := by
  have hf := (real.2 h).mp hr
  obtainₛ (point) v,vf,read := ⟪j ∈ w ↦ b ∈ w |
    (j = i ∧ b = a) ∨
    (j ≠ i ∧ rd_entry0_sat_l(j,b,h))⟫ using J
  case value =>
    intro j jw
    by_cases eq : j = i
    · subst j
      refine ⟨a,aw,.inl ⟨rfl,rfl⟩,?_⟩
      intro b hb
      rcases hb with ⟨_,rfl⟩|⟨no,_⟩
      · rfl
      · exact (no rfl).elim
    · obtain ⟨b,bw,jb⟩ := hf.2.2 j jw
      refine ⟨b,bw,.inr ⟨eq,jb⟩,?_⟩
      intro c hc
      rcases hc with ⟨no,_⟩|⟨_,jc⟩
      · exact (eq no).elim
      · exact hf.1.2 _ _ _ jb jc
  exact ⟨v,(real.2 v).mpr vf,(read i a).mpr ⟨iw,.inl ⟨rfl,rfl⟩⟩,
    fun j b ne jb => (read j b).mpr ⟨hf.input_mem_of_pairMember jb,.inr ⟨ne,jb⟩⟩⟩

include Z in
theorem gh_ln_header_exists (real : Baire_d J w R) {t l a b c : M.Domain}
    (tw : M.mem t w) (lw : M.mem l w) (aw : M.mem a w) (bw : M.mem b w) (cw : M.mem c w) :
    ∃ h, M.mem h R ∧ GhLNHeader w h t l a b c := by
  let ν (n : Nat) := Classical.choose (num_exists_l K n)
  have num (n : Nat) : Num_d n (ν n) := Classical.choose_spec (num_exists_l K n)
  have mem (n : Nat) := num_mem_l Z.1 real.1 (num n)
  have ne {i j : Nat} (h : i ≠ j) : ν i ≠ ν j :=
    fun e => h (num_injective_l K (num i) (e.symm ▸ num j))
  obtain ⟨v,vf,_⟩ := ZF.exists_constantFunction Z J (source:=w) tw
  obtain ⟨h₀,r₀,a₀,_⟩ := gh_ln_write_digit Z real ((real.2 v).mpr vf) (mem 0) tw
  obtain ⟨h₁,r₁,a₁,k₁⟩ := gh_ln_write_digit Z real r₀ (mem 1) lw
  obtain ⟨h₂,r₂,a₂,k₂⟩ := gh_ln_write_digit Z real r₁ (mem 2) aw
  obtain ⟨h₃,r₃,a₃,k₃⟩ := gh_ln_write_digit Z real r₂ (mem 3) bw
  obtain ⟨h,r₄,a₄,k₄⟩ := gh_ln_write_digit Z real r₃ (mem 4) cw
  exact ⟨h,r₄,⟨ν 0,mem 0,num 0,k₄ _ _ (ne (by decide)) (k₃ _ _ (ne (by decide)) (k₂ _ _ (ne (by decide))
    (k₁ _ _ (ne (by decide)) a₀)))⟩,
    ⟨ν 1,mem 1,num 1,k₄ _ _ (ne (by decide)) (k₃ _ _ (ne (by decide)) (k₂ _ _ (ne (by decide)) a₁))⟩,
    ⟨ν 2,mem 2,num 2,k₄ _ _ (ne (by decide)) (k₃ _ _ (ne (by decide)) a₂)⟩,
    ⟨ν 3,mem 3,num 3,k₄ _ _ (ne (by decide)) a₃⟩,⟨ν 4,mem 4,num 4,a₄⟩⟩

include Z in
theorem gh_ln_extend_rows (real : Baire_d J w R) {n H root default : M.Domain}
    (nw : M.mem n w) (hf : M.IsSetFunctionFromTo J H n R)
    (rr : M.mem root R) (dr : M.mem default R) :
    ∃ F, M.IsSetFunctionFromTo J F w R ∧ Rd_entry_d n root F ∧
      ∀ i v, Rd_entry_d i v H → Rd_entry_d i v F := by
  obtain ⟨m,suc,mw⟩ := real.1.1.2 n nw
  obtain ⟨G,gf,seq⟩ := Combinatorics.tr_append_l J K ((real.1.isOrdinal K).mem nw) suc hf rr
  obtainₛ (point) F,ff,read := ⟪i ∈ w ↦ a ∈ R |
    rd_entry0_sat_l(i,a,G) ∨ (i ∉ m ∧ a = default)⟫ using J
  case value =>
    intro i _
    by_cases im : M.mem i m
    · obtain ⟨a,ar,ia⟩ := gf.2.2 i im
      exact ⟨a,ar,.inl ia,fun b h => h.elim (gf.1.2 _ _ _ ia) (fun p => (p.1 im).elim)⟩
    · exact ⟨default,dr,.inr ⟨im,rfl⟩,fun b h =>
        h.elim (fun ib => (im (gf.input_mem_of_pairMember ib)).elim) (fun p => p.2.symm)⟩
  have move i a (h : Rd_entry_d i a G) :=
    (read i a).mpr ⟨(real.1.isOrdinal K).transitive m mw i (gf.input_mem_of_pairMember h),.inl h⟩
  exact ⟨F,ff,move n root ((seq n root).mpr (.inr ⟨rfl,rfl⟩)),
    fun i a h => move i a ((seq i a).mpr (.inl h))⟩

include Z in
theorem gh_ln_matrix (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    {H : M.Domain} (hf : M.IsSetFunctionFromTo J H w R) :
    ∃ q, M.mem q R ∧ ∀ i h, Rd_entry_d i h H → GhLNPayload w f g q i h := by
  obtainₛ (point) q,qf,read := ⟪k ∈ w ↦ a ∈ w | ∃ i ∈ w, ∃ j ∈ w, ∃ h ∈ R,
    rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧ rd_entry0_sat_l(i,h,H) ∧ rd_entry0_sat_l(j,a,h)⟫ using J
  case value =>
    intro k kw
    obtain ⟨i,iw,ki⟩ := idx.fst.2.1 k kw
    obtain ⟨j,jw,kj⟩ := idx.snd.2.1 k kw
    obtain ⟨h,hr,ih⟩ := hf.2.2 i iw
    obtain ⟨a,aw,ja⟩ := ((real.2 h).mp hr).2.2 j jw
    refine ⟨a,aw,⟨i,iw,j,jw,h,hr,ki,kj,ih,ja⟩,?_⟩
    rintro b ⟨i',_,j',_,h',_,ki',kj',ih',jb⟩
    obtain rfl := (fn0_function_l K idx.fst).1.2 _ _ _ ki ki'
    obtain rfl := (fn0_function_l K idx.snd).1.2 _ _ _ kj kj'
    obtain rfl := hf.1.2 _ _ _ ih ih'
    exact ((real.2 h).mp hr).1.2 _ _ _ ja jb
  refine ⟨q,(real.2 q).mpr qf,fun i h ih j jw a _ => ⟨?_,?_⟩⟩
  · intro ja
    have iw := hf.input_mem_of_pairMember ih
    obtain ⟨k,pair⟩ := oc_pair_exists_l J Z ((real.1.isOrdinal K).mem iw) ((real.1.isOrdinal K).mem jw)
    have kw := oc_pair_natural_l J Z real.1 iw jw pair
    obtain ⟨ki,kj⟩ := (idx.read k i j).mpr ⟨iw,jw,pair⟩
    exact ⟨k,kw,ki,kj,(read k a).mpr ⟨kw,i,iw,j,jw,h,hf.output_mem_of_pairMember ih,ki,kj,ih,ja⟩⟩
  · rintro ⟨k,_,ki,kj,ka⟩
    obtain ⟨_,i',_,j',_,h',_,ki',kj',ih',ja⟩ := (read k a).mp ka
    obtain rfl := (fn0_function_l K idx.fst).1.2 _ _ _ ki ki'
    obtain rfl := (fn0_function_l K idx.snd).1.2 _ _ _ kj kj'
    obtain rfl := hf.1.2 _ _ _ ih ih'
    exact ja

#print axioms gh_ln_header_exists
#print axioms gh_ln_extend_rows
#print axioms gh_ln_matrix
end UltimateL.Intro.RankMarker
