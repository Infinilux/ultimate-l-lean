import UltimateL_Woodin44ProfileOuterQuotient
import UltimateL_WoodinOneSignMinimumReturn

/-! Direct end-to-end return, conditional only at the named-Q source
interfaces specified below. Given the exact native equivalence supplied
by item ②-2 and Woodin's fixed-Q dichotomy, no ordinal numbering,
representative, bounded tree or new copy of the original test is input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded LargeCardinal Pmax FilterZF
open UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The native equivalence remains an equivalence on the same real
set. Even arbitrary entries of the native relation have native
coordinates, by transitivity down the Kuratowski pair. -/
theorem gh_profile_equiv_up {A R S : M.Domain} (sd : Seed (M:=M) A R S)
    (Q : (relativeModel Z S).Domain) (qr : Qt_equiv_d (sd.real Z) Q) : Qt_equiv_d R Q.val := by
  let W := la_model_zf_l S Z sd.transitive
  let e : FullMap (relativeModel Z S) M :=
    ⟨Subtype.val,(la_inner_l Z sd.transitive).inj,(la_inner_l Z sd.transitive).full⟩
  have en := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have coords {a b : M.Domain} (ab : Rd_entry_d a b Q.val) : La_d S a ∧ La_d S b := by
    obtain ⟨z,kp,zq⟩ := ab
    obtain ⟨s,t,hs,ht,hz⟩ := kp
    have tr {c d : M.Domain} (cc : La_d S c) (dc : M.mem d c) :=
      la_transitive_l S (ZF.models_kpi_l Z) sd.transitive cc dc
    have zS := tr Q.property zq
    exact ⟨tr (tr zS ((hz s).mpr (.inl rfl))) ((hs a).mpr rfl),
      tr (tr zS ((hz t).mpr (.inr rfl))) ((ht b).mpr (.inr rfl))⟩
  constructor
  · intro a ar
    let a' : (relativeModel Z S).Domain := ⟨a,la_transitive_l S (ZF.models_kpi_l Z)
      sd.transitive (sd.real Z).property ar⟩
    exact (en a' a' Q).mp (qr.refl a' ar)
  · intro a b ab
    obtain ⟨as',bs'⟩ := coords ab
    let a' : (relativeModel Z S).Domain := ⟨a,as'⟩
    let b' : (relativeModel Z S).Domain := ⟨b,bs'⟩
    exact (en b' a' Q).mp (qr.symm a' b' ((en a' b' Q).mpr ab))
  · intro a b c ab bc
    obtain ⟨as',bs'⟩ := coords ab
    let a' : (relativeModel Z S).Domain := ⟨a,as'⟩
    let b' : (relativeModel Z S).Domain := ⟨b,bs'⟩
    let c' : (relativeModel Z S).Domain := ⟨c,(coords bc).2⟩
    exact (en a' c' Q).mp (qr.trans a' b' c' ((en a' b' Q).mpr ab) ((en b' c' Q).mpr bc))

/-- Fixed native Q to actual small tree, with named rows and the outer
wellordering built in the proof. This is applied by unpacking the
actual SectionHeight/ProfileRow/RealPrefix tables returned by item ①.
Q is an independent ②-2 input, the dichotomy an independent theorem. -/
theorem gh_profile_small_projection_of_fixed_Q
    {A R S θ w o κ U F T T₀ B γ j Y V P Rows Tbl L Col : M.Domain}
    (seed : Seed (M:=M) A R S) (theta : ThetaAt Z seed θ)
    (real : Baire_d J w R) (ow : M.mem o w)
    (ok : M.IsOrdinal κ) (pair : M.IsCartesianProduct J U w κ) (space : Fseq_space_d J w U F)
    (core : GhActualLeftCore Z w U F T R B T₀) (tr : Tree_d F T₀)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w U F T₀ x ↔ M.mem x B))
    (go : M.IsOrdinal γ) (word : M.IsSetInjectionFromTo J j F γ)
    (neg : Cm_d R B Y) (pf : M.IsSetFunctionFromTo J P Y V)
    (ht : ∀ y G, Rd_entry_d y G P → SectionHeight Z w U T₀ y G)
    (tbl : M.IsSetFunctionFromTo J Tbl T₀ Rows)
    (row : ∀ p r, Rd_entry_d p r Tbl → ProfileRow Z Y P p r)
    (col : M.IsSetFunctionFromTo J Col T₀ L)
    (colRead : ∀ p s, M.mem p T₀ → RealPrefix Z w U p s → Rd_entry_d p s Col)
    (Q : (relativeModel Z S).Domain) (eqQ : Qt_equiv_d (seed.real Z) Q)
    (fit : ∀ Names, (∀ a v, Rd_entry_d a v Names ↔ M.mem a R ∧
        ∃ h, GhActualNamedNode Z w U F T R B T₀ o a h ∧ GhProfileNodeKey Col Tbl h v) →
      ∀ a b, M.mem a R → M.mem b R → (Rd_entry_d a b Q.val ↔ GhMatchesNamedKey (M:=M) Names a b))
    (dich : GhProfileQuotientDichotomy (la_model_zf_l S Z seed.transitive) (seed.real Z) Q)
    (noWO : ∀ O, ¬ M.IsSetCodedWellOrder J O R) :
    ∃ β, M.IsOrdinal β ∧ M.mem β θ ∧ GhDirectOrdinalProjection Z w β B := by
  obtain ⟨Names,nf,read,cov⟩ := gh_actual_left_profile_names Z real ow ok pair space core col tbl
  have agrees := fit Names read
  have hits a v (av : Rd_entry_d a v Names) : ∃ h, M.mem h T₀ ∧ GhProfileNodeKey Col Tbl h v := by
    obtain ⟨_,h,valid,hv⟩ := (read a v).mp av
    exact ⟨h,valid.1,hv⟩
  have outer := gh_actual_profile_outer_order Z (gh_profile_equiv_up Z seed Q eqQ) go word tr.1 col tbl hits agrees
  obtain ⟨β,u,bo,small,_,uf,_,ker⟩ := gh_profile_native_small_class_numbers Z seed theta Q eqQ dich outer noWO
  have fine a b v v' i (ai : Rd_entry_d a i u) (bi : Rd_entry_d b i u)
      (av : Rd_entry_d a v Names) (bv : Rd_entry_d b v' Names) : v=v' := by
    have same := (agrees a b (uf.input_mem_of_pairMember ai) (uf.input_mem_of_pairMember bi)).mp
      ((ker a b i i ai bi).mp rfl)
    rcases same with ⟨k,ak,bk⟩|⟨no,_⟩
    · exact (nf.2 a v k av ak).trans (nf.2 b k v' bk bv)
    · exact (no v av).elim
  obtain ⟨Lab,lf,_,same⟩ := gh_profile_retag_exact Z col tbl bo uf cov fine
  obtain ⟨C,η,G,gf,law⟩ := gh_rank_profile_source_tables Z real neg space tr col colRead lf tbl pf ht row
    (fun p q s a r t ps qs pa qa pr qt => (same p q s r t a a ps qs pr qt pa qa).mp rfl)
  obtain ⟨U',F',T',up,fs,tt,proj⟩ := gh_rank_profile_tree_from_source Z real pair space
    (fun x xr xb => (old x (fn0_of_function_l K ((real.2 x).mp xr))).mpr xb) lf gf law
  exact ⟨β,bo,small,U',F',T',up,fs,tt,proj⟩

/-- The final application is the project's existing one-sign return,
so both native trees concern the very same E, x, f, g. -/
theorem gh_profile_return_small_projection
    {w R A S θ B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (seed : Seed (M:=M) A R S)
    (theta : ThetaAt Z seed θ) {v x f g E : (relativeModel Z S).Domain}
    (low : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v (seed.real Z))
    (er : (relativeModel Z S).MemberSubset E (seed.real Z))
    (original : GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z))
    (self : FlipReduces (M:=relativeModel Z S) v (seed.real Z) E E)
    (high : EitherReduces (M:=M) w R E.val B) (br : M.MemberSubset B R)
    (smallTree : ∃ β, M.IsOrdinal β ∧ M.mem β θ ∧ GhDirectOrdinalProjection Z w β B) :
    ∃ C p : (relativeModel Z S).Domain, M.mem p.val θ ∧ Cm_d (seed.real Z) E C ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p E ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p C ∧
      GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z) := by
  obtain ⟨β,_,small,t⟩ := smallTree
  exact gh_direct_high_projection_one_sign_return Z real ad seed theta low er original self high br small t


/-- Complete fixed-Q downstream chain at one entry point; it does not
accept a target tree or any prior class numbering. The fixed-Q
Woodin dichotomy remains explicitly named until independently proved. -/
theorem gh_profile_fixed_Q_one_sign_scs
    {A R S θ w o κ U F T T₀ B γ j Y V P Rows Tbl L Col : M.Domain}
    (seed : Seed (M:=M) A R S) (theta : ThetaAt Z seed θ)
    (real : Baire_d J w R) (ow : M.mem o w)
    (ok : M.IsOrdinal κ) (pair : M.IsCartesianProduct J U w κ) (space : Fseq_space_d J w U F)
    (core : GhActualLeftCore Z w U F T R B T₀) (tr : Tree_d F T₀)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w U F T₀ x ↔ M.mem x B))
    (go : M.IsOrdinal γ) (word : M.IsSetInjectionFromTo J j F γ)
    (neg : Cm_d R B Y) (pf : M.IsSetFunctionFromTo J P Y V)
    (ht : ∀ y G, Rd_entry_d y G P → SectionHeight Z w U T₀ y G)
    (tbl : M.IsSetFunctionFromTo J Tbl T₀ Rows)
    (row : ∀ p r, Rd_entry_d p r Tbl → ProfileRow Z Y P p r)
    (col : M.IsSetFunctionFromTo J Col T₀ L)
    (colRead : ∀ p s, M.mem p T₀ → RealPrefix Z w U p s → Rd_entry_d p s Col)
    (Q : (relativeModel Z S).Domain) (eqQ : Qt_equiv_d (seed.real Z) Q)
    (fit : ∀ Names, (∀ a v, Rd_entry_d a v Names ↔ M.mem a R ∧
        ∃ h, GhActualNamedNode Z w U F T R B T₀ o a h ∧ GhProfileNodeKey Col Tbl h v) →
      ∀ a b, M.mem a R → M.mem b R → (Rd_entry_d a b Q.val ↔ GhMatchesNamedKey (M:=M) Names a b))
    (dich : GhProfileQuotientDichotomy (la_model_zf_l S Z seed.transitive) (seed.real Z) Q)
    (noWO : ∀ O, ¬ M.IsSetCodedWellOrder J O R)
    (ad : AD_d J) {v x f g E : (relativeModel Z S).Domain}
    (low : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v (seed.real Z))
    (er : (relativeModel Z S).MemberSubset E (seed.real Z))
    (original : GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z))
    (self : FlipReduces (M:=relativeModel Z S) v (seed.real Z) E E)
    (high : EitherReduces (M:=M) w R E.val B) (br : M.MemberSubset B R) :
    ∃ C p : (relativeModel Z S).Domain, M.mem p.val θ ∧ Cm_d (seed.real Z) E C ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p E ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p C ∧
      GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z) := by
  exact gh_profile_return_small_projection Z real ad seed theta low er original self high br
    (gh_profile_small_projection_of_fixed_Q Z seed theta real ow ok pair space core tr old go word
      neg pf ht tbl row col colRead Q eqQ fit dich noWO)

#print axioms gh_profile_fixed_Q_one_sign_scs
#print axioms gh_profile_equiv_up
#print axioms gh_profile_small_projection_of_fixed_Q
#print axioms gh_profile_return_small_projection
end UltimateL.Intro.RankMarker
