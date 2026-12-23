import UltimateL_WoodinGHPlayPosition

/-! Totalize ordinal choices using a default away from a large
set. Appending one chosen digit to a family of words gives a total
family in the next dimension. -/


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

include Z in
theorem gh_play_choice (ord : M.IsOrdinal P) (ne : ∃ i, M.mem i P)
    (D : M.Domain) (total : ∀ S, M.mem S A → ∃ i, M.mem i P ∧ Rd_entry_d S i F) :
    ∃ f, Fn0_d D P f ∧ ∀ S, M.mem S A → ∀ i, Rd_entry_d S i f → Rd_entry_d S i F := by
  obtain ⟨k,kp⟩ := ne
  obtainₛ (point) f,ff,read := ⟪S ∈ D ↦ i ∈ P |
    (S ∈ A ∧ i ∈ P ∧ rd_entry0_sat_l(S,i,F) ∧ ∀ j ∈ i, ¬ rd_entry0_sat_l(S,j,F)) ∨
    (S ∉ A ∧ GhEqual(i,k))⟫ using J
  case value =>
    intro S _
    by_cases sa : M.mem S A
    · obtainₛ B,h := ⟪i ∈ P | rd_entry0_sat_l(S,i,F)⟫
      obtain ⟨i,ip,si⟩ := total S sa
      obtain ⟨j,jb,least⟩ := KP.mem_minimal_exists_d K ⟨i,(h i).mpr ⟨ip,si⟩⟩
      obtain ⟨jp,sj⟩ := (h j).mp jb
      refine ⟨j,jp,.inl ⟨sa,jp,sj,fun l lj sl =>
        least l ((h l).mpr ⟨ord.transitive j jp l lj,sl⟩) lj⟩,?_⟩
      intro l alt
      obtain ⟨_,lp,sl,no⟩ := alt.resolve_right fun q => q.1 sa
      rcases KP.ordinal_trichotomy_l K (ord.mem jp) (ord.mem lp) with eq|lt|gt
      · exact eq
      · exact (no j lt sj).elim
      · exact (least l ((h l).mpr ⟨lp,sl⟩) gt).elim
    · exact ⟨k,kp,.inr ⟨sa,rfl⟩,fun _ h => (h.resolve_left fun e => sa e.1).2.symm⟩
  exact ⟨f,fn0_of_function_l K ff,fun S sa i si =>
    (((read S i).mp si).2.resolve_right fun e => e.1 sa).2.2.1⟩

include Z in
theorem gh_append_unique (suc : M.SuccessorOf m n)
    (tf : Fn0_d n P t) (uf : Fn0_d m P u) (vf : Fn0_d m P v)
    (tu : M.MemberSubset t u) (tv : M.MemberSubset t v)
    (ui : Rd_entry_d n i u) (vi : Rd_entry_d n i v) : u = v := by
  apply uf.ext_l Z.1 vf
  intro j jm
  rcases (suc j).mp jm with jn|eq
  · obtain ⟨l,_,d,jl,dt⟩ := tf.2.1 j jn
    exact ⟨l,⟨d,jl,tu d dt⟩,⟨d,jl,tv d dt⟩⟩
  obtain rfl := Z.1.eq_of_same_members j n eq
  exact ⟨i,ui,vi⟩

include Z hw nw suc xs af ys in
theorem gh_append_family (ff : Fn0_d D P f) :
    ∃ β, Fn0_d D Y β ∧ ∀ S v i, Rd_entry_d S v α → Rd_entry_d S i f →
      ∃ u, Rd_entry_d S u β ∧ M.MemberSubset v u ∧ Rd_entry_d n i u := by
  obtainₛ (point) β,bf,h := ⟪S ∈ D ↦ u ∈ Y | Fn0_d(m,P,u) ∧ ∃ v i,
    rd_entry0_sat_l(S,v,α) ∧ rd_entry0_sat_l(S,i,f) ∧ v ⊆ u ∧ rd_entry0_sat_l(n,i,u)⟫ using J
  case value =>
    intro S sd
    obtain ⟨v,vx,sv⟩ := af.2.1 S sd
    obtain ⟨i,ip,si⟩ := ff.2.1 S sd
    have vf := (xs v).mp vx
    obtain ⟨u,uf,vu,ui⟩ := gh_play_append Z ((hw.isOrdinal K).mem nw) suc vf ip
    refine ⟨u,(ys u).mpr uf,⟨uf,v,i,sv,si,vu,ui⟩,?_⟩
    rintro r ⟨rf,t,j,st,sj,tr,rj⟩
    obtain rfl := (fn0_function_l K af).1.2 _ _ _ sv st
    obtain rfl := (fn0_function_l K ff).1.2 _ _ _ si sj
    exact gh_append_unique Z suc vf uf rf vu tr ui rj
  refine ⟨β,fn0_of_function_l K bf,?_⟩
  intro S v i sv si
  obtain ⟨u,_,su⟩ := bf.2.2 S (af.bound_l sv).1
  obtain ⟨_,_,t,j,st,sj,z⟩ := (h S u).mp su
  obtain rfl := (fn0_function_l K af).1.2 _ _ _ sv st
  obtain rfl := (fn0_function_l K ff).1.2 _ _ _ si sj
  exact ⟨u,su,z⟩

#print axioms gh_play_choice
#print axioms gh_append_unique
#print axioms gh_append_family
end UltimateL.Intro.RankMarker
