import UltimateL_Woodin44Item23OriginalReturn

/-! Apply the fixed-equivalence dichotomy to the positive-tree
profile names for the same original N,x,f,g,E.  The fixed Q and its
agreement with the actual profile names are item ②-2, not proved here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded LargeCardinal Pmax FilterZF
open UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- A finer equivalence need only preserve actual rows when both names are
valid. Unlike exact profile equality, its externally wellordered quotient
does NOT follow from minima of the old node codes. It is a separate input. -/
theorem gh_cj_small_projection_of_refinement
    {A R S θ w o κ U F T T₀ B Y V P Rows Tbl L Col : M.Domain}
    (seed : Seed (M:=M) A R S) (theta : ThetaAt Z seed θ)
    (real : Baire_d J w R) (ow : M.mem o w)
    (ok : M.IsOrdinal κ) (pair : M.IsCartesianProduct J U w κ) (space : Fseq_space_d J w U F)
    (core : GhActualLeftCore Z w U F T R B T₀) (tr : Tree_d F T₀)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w U F T₀ x ↔ M.mem x B))
    (neg : Cm_d R B Y) (pf : M.IsSetFunctionFromTo J P Y V)
    (ht : ∀ y G, Rd_entry_d y G P → SectionHeight Z w U T₀ y G)
    (tbl : M.IsSetFunctionFromTo J Tbl T₀ Rows)
    (row : ∀ p r, Rd_entry_d p r Tbl → ProfileRow Z Y P p r)
    (col : M.IsSetFunctionFromTo J Col T₀ L)
    (colRead : ∀ p s, M.mem p T₀ → RealPrefix Z w U p s → Rd_entry_d p s Col)
    (Q : (relativeModel Z S).Domain) (eqQ : Qt_equiv_d (seed.real Z) Q)
    (fit : ∀ Names, (∀ a v, Rd_entry_d a v Names ↔ M.mem a R ∧
        ∃ h, GhActualNamedNode Z w U F T R B T₀ o a h ∧ GhProfileNodeKey Col Tbl h v) →
      ∀ a b r t, Rd_entry_d a b Q.val → Rd_entry_d a r Names → Rd_entry_d b t Names → r=t)
    (outer : ∃ q C O, Qt_map_d R Q.val q C ∧ M.IsSetCodedWellOrder J O C)
    (dich : GhProfileQuotientDichotomy (la_model_zf_l S Z seed.transitive) (seed.real Z) Q)
    (noWO : ∀ O, ¬ M.IsSetCodedWellOrder J O R) :
    ∃ β, M.IsOrdinal β ∧ M.mem β θ ∧ GhDirectOrdinalProjection Z w β B := by
  obtain ⟨Names,_,read,cov⟩ := gh_actual_left_profile_names Z real ow ok pair space core col tbl
  have agrees := fit Names read
  obtain ⟨β,u,bo,small,_,uf,_,ker⟩ := gh_profile_native_small_class_numbers Z seed theta Q eqQ dich outer noWO
  have fine a b v v' i (ai : Rd_entry_d a i u) (bi : Rd_entry_d b i u)
      (av : Rd_entry_d a v Names) (bv : Rd_entry_d b v' Names) : v=v' := by
    exact agrees a b v v' ((ker a b i i ai bi).mp rfl) av bv
  obtain ⟨Lab,lf,_,same⟩ := gh_profile_retag_exact Z col tbl bo uf cov fine
  obtain ⟨C,η,G,gf,law⟩ := gh_rank_profile_source_tables Z real neg space tr col colRead lf tbl pf ht row
    (fun p q s a r t ps qs pa qa pr qt => (same p q s r t a a ps qs pr qt pa qa).mp rfl)
  obtain ⟨U',F',T',up,fs,tt,proj⟩ := gh_rank_profile_tree_from_source Z real pair space
    (fun x xr xb => (old x (fn0_of_function_l K ((real.2 x).mp xr))).mpr xb) lf gf law
  exact ⟨β,bo,small,U',F',T',up,fs,tt,proj⟩

theorem gh_cj_item23_refining_Q_trees
    {A R S θ w o κ U F T T₀ B Y V P Rows Tbl L Col : M.Domain}
    (seed : Seed (M:=M) A R S) (theta : ThetaAt Z seed θ)
    (real : Baire_d J w R) (ow : M.mem o w)
    (ok : M.IsOrdinal κ) (pair : M.IsCartesianProduct J U w κ) (space : Fseq_space_d J w U F)
    (core : GhActualLeftCore Z w U F T R B T₀) (tr : Tree_d F T₀)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w U F T₀ x ↔ M.mem x B))
    (neg : Cm_d R B Y) (pf : M.IsSetFunctionFromTo J P Y V)
    (ht : ∀ y G, Rd_entry_d y G P → SectionHeight Z w U T₀ y G)
    (tbl : M.IsSetFunctionFromTo J Tbl T₀ Rows)
    (row : ∀ p r, Rd_entry_d p r Tbl → ProfileRow Z Y P p r)
    (col : M.IsSetFunctionFromTo J Col T₀ L)
    (colRead : ∀ p s, M.mem p T₀ → RealPrefix Z w U p s → Rd_entry_d p s Col)
    (Q : (relativeModel Z S).Domain) (eqQ : Qt_equiv_d (seed.real Z) Q)
    (fit : ∀ Names, (∀ a v, Rd_entry_d a v Names ↔ M.mem a R ∧
        ∃ h, GhActualNamedNode Z w U F T R B T₀ o a h ∧ GhProfileNodeKey Col Tbl h v) →
      ∀ a b r t, Rd_entry_d a b Q.val → Rd_entry_d a r Names → Rd_entry_d b t Names → r=t)
    (outer : ∃ q C O, Qt_map_d R Q.val q C ∧ M.IsSetCodedWellOrder J O C)
    (noWO : ∀ O, ¬ M.IsSetCodedWellOrder J O R)
    (ad : AD_d J) {v x f g E : (relativeModel Z S).Domain}
    (low : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v (seed.real Z))
    (adN : AD_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))))
    (dcN : Dc_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v)
    (ib : ∀ B, (relativeModel Z S).MemberSubset B (seed.real Z) →
      GhCjInfinityBorel (la_model_zf_l S Z seed.transitive) (seed.real Z) B)
    (er : (relativeModel Z S).MemberSubset E (seed.real Z))
    (original : GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z))
    (self : FlipReduces (M:=relativeModel Z S) v (seed.real Z) E E)
    (high : EitherReduces (M:=M) w R E.val B) (br : M.MemberSubset B R) :
    ∃ C p : (relativeModel Z S).Domain, M.mem p.val θ ∧ Cm_d (seed.real Z) E C ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p E ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p C ∧
      GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z) := by
  have dich := gh_cj_ADplus_fixed_equivalence (la_model_zf_l S Z seed.transitive) low adN dcN eqQ ib
  exact gh_profile_return_small_projection Z real ad seed theta low er original self high br
    (gh_cj_small_projection_of_refinement Z seed theta real ow ok pair space core tr old
      neg pf ht tbl row col colRead Q eqQ fit outer dich noWO)

#print axioms gh_cj_item23_refining_Q_trees
end UltimateL.Intro.RankMarker
