import UltimateL_WoodinGHHfSubset
import UltimateL_WoodinGHClubBasis

/-! Every actual subset of the internally hereditarily finite sets is
already present at a single fixed limit Jensen level over the reals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}

theorem gh_hf_powers (real : Baire_d J w R) (lim : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C)
    (wb : M.mem w b) (rc : M.mem R C) (rank : V_d J w V)
    (inside : M.MemberSubset X V) : M.mem X C := by
  have hw := real.1
  have wc := ja_ordinal_subset_l P₀ tr lim.1 lev.2 w wb
  obtain ⟨B,jb⟩ := ja_value_exists_l S P₀ w
  have bc := ja_mem_l S P₀ wb jb lev.2
  have tb := ja_transitive_l S P₀ tr jb
  have rb := plain_jensen_limit_rud Z (hw.isLimitOrdinal K) ⟨hw.isOrdinal K,jb⟩
  have sub := ja_ordinal_subset_l P₀ tr (hw.isOrdinal K) jb
  obtain ⟨T,tC,space⟩ := gh_club_words Z hw lim tr lev wc bc rb sub
  obtain ⟨D,dc,idx⟩ := gh_club_word_index Z hw lim tr lev wc bc tb rb sub tC space
  exact gh_hf_subset Z real lim tr lev wc rc bc rb sub tC space dc idx rank inside

theorem gh_hf_stage (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (seed : Seed (M:=M) A R S) (ju : Ja_d (M:=M) S κ U) (rank : V_d J w V) :
    ∃ b C, M.mem b κ ∧ Ja_d (M:=M) S b C ∧ M.mem C U ∧ M.TransitiveSet C ∧ M.mem w C ∧
      ∀ X, M.MemberSubset X V → M.mem X C := by
  have tr := seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,_,ps,_⟩ := seed
    exact tr p ps R ((pair R).mpr (.inr rfl))
  obtain ⟨b,_,lim,wb,bk,_⟩ := ZF.oa_omega_bound_l Z J real.1 reg.isLimitOrdinal reg wk wk
  obtain ⟨C,lc⟩ := ja_value_exists_l S P₀ b
  have lev : Ja_d (M:=M) S b C := ⟨lim.1,lc⟩
  have tc := ja_transitive_l S P₀ tr lc
  have rc := tc S (gh_club_seed_inside Z lim lev) R rs
  exact ⟨b,C,bk,lev,ja_mem_l S P₀ bk lc ju.2,tc,ja_ordinal_subset_l P₀ tr lim.1 lc w wb,
    fun _ => gh_hf_powers Z real lim tr lev wb rc rank⟩

theorem gh_hf_elements {α : M.Domain} (hw : M.IsOmega w) (ty : M.TransitiveSet Y) (xy : M.mem X Y)
    (rel : Vr_d Y α X) (small : ∀ i, M.mem i α → M.mem i w ∨ i = w)
    (rank : V_d J w V) (t) (tx : M.mem t X) : M.MemberSubset t V := by
  obtain ⟨W,rw⟩ := ZF.v_exists_l J Z (rel.ordinal_l xy)
  obtain ⟨i,D,ia,ri,td⟩ := (ZF.v_unfold_l J Z rw t).mp (rel.subset_l Z ty xy rw t tx)
  have iw : M.MemberSubset i w := by
    rcases small i ia with h|rfl
    · exact (hw.isOrdinal K).transitive i h
    exact fun _ h => h
  exact fun x xt => ZF.v_mono_l J Z ri rank iw x (td x xt)

#print axioms gh_hf_powers
#print axioms gh_hf_stage
#print axioms gh_hf_elements
end UltimateL.Intro.RankMarker
