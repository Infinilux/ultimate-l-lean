import UltimateL_WoodinGHPlayBase

/-! At the empty word all maximal filters agree. The root
is legal for any branch and the new label can be read immediately. -/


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
variable (au : M.mem A U) (sf : Fn0_d n w s) (op : M.IsOrdinal P)
variable (ne : ∃ c, M.mem c δ)
    (plenty : ∀ i W, M.mem i w → GhPoolEntry (M := M) w P i W →
      ∃ B, M.mem B U ∧ ∀ S, M.mem S B → ∃ r, M.mem r S ∧ Rd_entry_d r W L)
variable (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (root : GhPoolEntry (M := M) w P z V)

include Z zero in
theorem gh_zero_sub (sub : M.MemberSubset t z) : t = z :=
  Z.1.eq_of_same_members t z fun i => ⟨sub i,fun h => (zero i h).elim⟩

include Z zero zw root in
theorem gh_legal_root (branch : GhPlayBranch (M := M) w P Q T x y)
    (ff : Fn0_d I E F) (zv : Rd_entry_d z V F) :
    GhLegalHistory (M := M) w P Q T x F z z := by
  obtain ⟨X,xs,ul,_⟩ := root
  intro i _ iz u W _ uz uw
  have eq := gh_zero_sub Z zero iz
  have eq' := gh_zero_sub Z zero uz
  subst i
  subst u
  obtain rfl := (fn0_function_l K ff).1.2 _ _ _ zv uw
  refine ⟨⟨z,gh_empty_word zero w,fun d di => (zero d di).elim,X,ul.1.2.1,?_⟩,?_⟩
  · intro v vx
    have vf := (xs v).mp vx
    have vy : M.MemberSubset v y := by
      intro d dv
      obtain ⟨k,ki,_⟩ := vf.1 d dv
      exact (zero k ki).elim
    exact ⟨vf,branch.2.2 z zw z v (gh_empty_word zero w) (fun d di => (zero d di).elim) vf vy⟩
  · intro j _ ji t U _ ti tu
    have e := gh_zero_sub Z zero ji
    have e' := gh_zero_sub Z zero ti
    subst j
    subst t
    obtain rfl := (fn0_function_l K ff).1.2 _ _ _ zv tu
    exact rq_project_at_refl Z

include Z hw dc idx zero zw root in
set_option maxHeartbeats 1700000 in
theorem gh_position_root (branch : GhPlayBranch (M := M) w P Q T x y)
    (pool : GhCountedPool (M := M) w E)
    (image : ∀ r W, M.mem r S → Rd_entry_d r W L → M.mem W E)
    (all : ∀ n, M.mem n w → ∃ W, M.mem W E ∧ GhPoolEntry (M := M) w P n W)
    (ranks : GhRanksForPool Z w P Q T x E κ θ) :
    ∃ a, GhPosition (M := M) w P Q T κ θ I L S x y z z z V a := by
  obtain ⟨J₀,lf,uniq⟩ := pool
  have inj : M.IsSetInjectionFromTo J J₀ E w := ⟨fn0_function_l K lf,uniq⟩
  obtain ⟨N,nf,good⟩ := gh_base_rows Z hw dc all
  obtain ⟨F,ff,rows,decode⟩ := gh_decode_table Z hw idx inj nf good
  obtain ⟨C,rank⟩ := ranks I F idx ff rows
  have zf := gh_empty_word zero w
  obtain ⟨W,_,zw'⟩ := ff.2.1 z ((idx z).mpr ⟨z,zw,fn0_function_l K zf⟩)
  obtain ⟨X,xs,v,cv⟩ := root
  obtain ⟨Y,ys,u,_⟩ := rows z z W zw zf zw'
  obtain rfl := gh_root_filter Z zero xs v ys u
  obtain ⟨a,_,za⟩ := rank.1 z zw z zf
  refine ⟨a,branch,fun i iz => (zero i iz).elim,fun i iz => (zero i iz).elim,
    E,F,C,z,ff,gh_supply Z hw inj image decode,rank,zf,zw',za,?_⟩
  exact gh_legal_root Z zero zw ⟨X,xs,v,cv⟩ branch ff zw'

#print axioms gh_zero_sub
#print axioms gh_legal_root
#print axioms gh_position_root
end UltimateL.Intro.RankMarker
