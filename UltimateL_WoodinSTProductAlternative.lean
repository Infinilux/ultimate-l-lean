import UltimateL_WoodinSTSimultaneous
import UltimateL_WoodinSTCountableAttainment

/-! In the actual same-real L(A,R) from the trace, failure of
attainment would force a *specific* bounded parameter's genuine
omega-two degree product strictly above δ. Equality does not obstruct
the argument. Neither an external choice of codes nor a generic
absoluteness hypothesis is used here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R δ z I E V θ W : M.Domain}

def GhSTWideProduct (w R δ : M.Domain) : Prop :=
  ∃ S ξ D U κ o A B H γ q, M.mem ξ δ ∧ M.MemberSubset S ξ ∧
    GhSDegrees S R D ∧ GhSCone (M:=M) R D U ∧ FilterZF.Maximal_d (ℳ:=M) D U ∧
    FilterZF.Cc_d w D U ∧ GhLarsonOmegaTwoProduct Z w S R D U κ o A B H γ q ∧ M.mem δ γ

theorem gh_st_wide_rectangle (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (det : GhOrdinalDeterminacy Z w R θ)
    (sup : GhSTWidthSup Z w R θ δ)
    (cells : GhSTCells (M:=M) R δ W) (cmp : GhSTCellOrder Z w R δ W E)
    (fam : GhSTSimultaneous Z w R δ z I E V)
    (no : ¬ GhSTWidth Z w R δ) :
    ∃ r X P Q B τ Y, M.mem r V ∧ GhSTRaw (M:=M) r X P Q B τ Y ∧ M.mem δ X := by
  apply Classical.byContradiction
  intro bad
  apply no
  refine gh_st_attained_of_cell_codes Z real ad dc th det sup cells cmp
    (gh_st_simultaneous_join Z th sup.small fam ?_)
  intro r rv X P Q B τ Y raw
  obtain ⟨_,_,_,_,_,_,raw',_,_,_,_,_,code⟩ := fam.entries r rv
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_st_raw_eq raw raw'
  rcases KP.ordinal_trichotomy_l K code.ordinal sup.card.1 with eq|lt|gt
  · exact eq ▸ (fun _ => id)
  · exact sup.card.1.transitive.memberSubset lt
  exact (bad ⟨r,_,_,_,_,_,_,rv,raw,gt⟩).elim

theorem gh_st_wide_product (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (det : GhOrdinalDeterminacy Z w R θ)
    (sup : GhSTWidthSup Z w R θ δ)
    (cells : GhSTCells (M:=M) R δ W) (cmp : GhSTCellOrder Z w R δ W E)
    (fam : GhSTSimultaneous Z w R δ z I E V)
    (no : ¬ GhSTWidth Z w R δ) : GhSTWideProduct Z w R δ := by
  obtain ⟨r,_,_,_,_,_,_,rv,raw,dx⟩ :=
    gh_st_wide_rectangle Z real ad dc th det sup cells cmp fam no
  obtain ⟨_,_,_,_,_,_,rw',⟨_,_,bound,_⟩,_⟩ := fam.entries r rv
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_st_raw_eq raw rw'
  obtain ⟨S,ξ,D,U,κ,o,A,B,H,γ,q,_,lt,sub,deg,mu,ultra,cc,prod,le⟩ := bound
  exact ⟨S,ξ,D,U,κ,o,A,B,H,γ,q,lt,sub,deg,mu,ultra,cc,prod,le δ dx⟩

def GhSTLimitFailure (w R δ : M.Domain) : Prop :=
  (∀ ν, M.IsCofinality J ν δ → M.mem w ν) ∧
  (∀ a, M.mem a δ → ∃ κ, M.mem a κ ∧ M.mem κ δ ∧ GhSTWidth Z w R κ) ∧
  GhSTWideProduct Z w R δ

set_option maxHeartbeats 3800000 in
theorem gh_st_trace_product_alternative : GhTraced fun {_N} W R => ∃ w θ δ,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R ∧ Theta (kp_pair_l (ZF.modelsKP W)) R θ ∧
    GhSTWidthSup W w R θ δ ∧ (GhSTWidth W w R δ ∨ GhSTLimitFailure W w R δ) := by
  intro V C cnt pc tr v R A S outer sub ub seed D
  let N := relativeModel D S
  let W := la_model_zf_l S D seed.transitive
  let a : N.Domain := ⟨A,seed.contains_left D⟩
  let U := seed.real D
  obtain ⟨s,hs⟩ := seed_exists W a U
  have whole : ∀ x, La_d s x := by
    have same : s.val = S := (hs.image D W (la_inner_l D seed.transitive)).unique D seed
    have eq : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : N.Domain) := Subtype.ext same
    rw [eq]
    exact la_model_all_l D seed.transitive
  obtain ⟨ad,_,w,θ,real,th,dc,det⟩ := gh_traced_local_ad_plus_checked V C cnt pc tr outer sub ub seed
  obtain ⟨δ,sup⟩ := gh_st_width_supremum W (A:=a) (R:=U) real ad dc (fun y hy => sub y.val hy) hs whole th
  refine ⟨w,θ,δ,real,th,sup,?_⟩
  by_cases hit : GhSTWidth W w U δ
  · exact .inl hit
  have wd := gh_st_width_above_omega W real ad dc th sup
  have inf : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) w δ :=
    ⟨sup.card,ZF.exists_inclusionInjection W _ (sup.card.1.transitive.memberSubset wd)⟩
  obtain ⟨Words,fs⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP W)) W real.1 w
  obtain ⟨Y,E,z,I,cells,ord,fam⟩ := gh_st_trace_native_family V C cnt pc tr outer sub ub seed
    w θ δ Words real th inf wd sup.small fs
  obtain ⟨V',allCodes⟩ := gh_st_simultaneous W real ad dc inf wd fs fam
  exact .inr ⟨fun _ cf => gh_st_unattained_cofinality W real ad dc th sup hit cf,
    (gh_st_unattained_limit W real ad dc th sup hit).2,
    gh_st_wide_product W real ad dc th det sup cells ord allCodes hit⟩

#print axioms gh_st_wide_rectangle
#print axioms gh_st_wide_product
#print axioms gh_st_trace_product_alternative
end UltimateL.Intro.RankMarker
