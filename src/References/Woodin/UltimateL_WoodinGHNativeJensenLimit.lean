import UltimateL_WoodinGHNativePresentedCarrier
import UltimateL_WoodinGHUnionLevels
import UltimateL_WoodinGHMarkedMap
import UltimateL_WoodinRemark44JensenCover

/-! The precise ordinal union needed at a relative Jensen limit.
Only a cofinal family of target-column restrictions is used. The
internally definable indexing relation is constructed, not chosen. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g S A β U ρ I F : M.Domain}

set_predicate GhJensenLimitRow / ghJensenLimitRow_m (w R f g S I F i c) in M :=
  ⟪∃ b, rd_entry0_sat_l(i,b,I) ∧
    (∃ X, Relative.ja_value_sat_l(S,b,X) ∧ GhForwardEdge(w,R,f,g,X,F,c))⟫

/-- The actual marked surjection is available below (Theta), independently
of whether any target-column graph restriction is presented. -/
theorem gh_native_jensen_limit_names
    (real : Baire_d J w R) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (bt : M.mem β θ) (hi : Ja_d S β U) :
    ∃ F, M.IsSetFunctionFromTo J F R U ∧ M.IsSetSurjectiveOnto J F R U ∧
      ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F := by
  obtain ⟨F,ff,fo⟩ := ja_below_theta_surjected_by_reals Z real th bt sub seed hi
  have rs : M.MemberSubset R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  have su := ja_seed_l S (ZF.models_kpi_l Z) hi.2
  exact gh_marked_surjection Z real idx (fun x xr => su x (rs x xr)) ff fo

set_option maxHeartbeats 2200000 in
/-- Reconstruct one homogeneous *exact* whole limit graph from its
restrictions on one cofinal array of names in the same internal naming (F).
Only union closure at the cofinal index length (
ho) is used; the
height (eta) itself need not be below the first failing length. -/
theorem gh_native_jensen_limit_of_cofinal_rows
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (trS : M.TransitiveSet S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (fn : M.IsSetFunctionFromTo J F R U) (onto : M.IsSetSurjectiveOnto J F R U)
    (mark : ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F)
    (ifn : M.IsSetFunctionFromTo J I ρ β)
    (cof : ∀ b, M.mem b β → ∃ i, M.mem i ρ ∧ ∃ v, Rd_entry_d i v I ∧ (b = v ∨ M.mem b v))
    (closed : GhUnionClosed Z w R θ ρ)
    (rows : ∀ i, M.mem i ρ → GhPointclass Z w R θ (GhJensenLimitRow (M := M) w R f g S I F i)) :
    GhNativeCarrier Z w R θ f g U := by
  have K' := ZF.models_kpi_l Z
  have tr := ja_transitive_l S K' trS lev.2
  obtain ⟨E,P,sub,_,edgeRead,edge,wc⟩ := gh_forward_code Z real idx tr fn onto
  obtainₛ V,un := ⟪ρ ∪ R⟫
  obtainₛ W,_rel,wr := ⟪i,c ∈ V | GhJensenLimitRow(w,R,f,g,S,I,F,i,c)⟫ using J
  have tab i (ir : M.mem i ρ) c (cr : M.mem c R) :
      Rd_entry_d i c W ↔ GhJensenLimitRow (M := M) w R f g S I F i c :=
    (wr i c).trans ((and_iff_right ((un i).mpr (.inl ir))).trans
      (and_iff_right ((un c).mpr (.inr cr))))
  have ep : GhPointclass Z w R θ (fun c => ∃ i, M.mem i ρ ∧ Rd_entry_d i c W) :=
    gh_pc_union Z real closed fun i ir =>
      gh_pc_congr Z (rows i ir) fun c hc => (tab i ir c ((real.2 c).mpr (fn0_function_l K hc))).symm
  have ee (c : M.Domain) (cr : M.mem c R) : M.mem c E ↔
      ∃ a b x y, M.mem a R ∧ M.mem b R ∧ GhCodePair w f g a b c ∧
        Rd_entry_d a x F ∧ Rd_entry_d b y F ∧ M.mem x y := by
    constructor
    · intro ce
      obtain ⟨a,b,af,bf,pair⟩ := gh_adj_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
      have ar := (real.2 a).mpr (fn0_function_l K af)
      have br := (real.2 b).mpr (fn0_function_l K bf)
      obtain ⟨x,_,ax⟩ := fn.2.2 a ar
      obtain ⟨y,_,by'⟩ := fn.2.2 b br
      exact ⟨a,b,x,y,ar,br,pair,ax,by',(edge a b x y ax by').mp
        ((edgeRead a b).mpr ⟨ar,br,c,pair,ce⟩)⟩
    · rintro ⟨a,b,x,y,ar,br,pair,ax,by',xy⟩
      obtain ⟨_,_,d,cd,de⟩ := (edgeRead a b).mp ((edge a b x y ax by').mpr xy)
      exact gh_pair_unique Z idx (fn0_of_function_l K ((real.2 a).mp ar))
        (fn0_of_function_l K ((real.2 b).mp br)) cd pair ▸ de
  have law c (cr : M.mem c R) : M.mem c E ↔ ∃ i, M.mem i ρ ∧ Rd_entry_d i c W := by
    constructor
    · intro ce
      obtain ⟨a,b,x,y,ar,br,cp,ax,by',xy⟩ := (ee c cr).mp ce
      obtain ⟨j,jb,T',lt,yt⟩ := (ja_limit_l S K' lim lev.2 y).mp (fn.output_mem_of_pairMember by')
      obtain ⟨i,ir,k,ik,jk⟩ := cof j jb
      obtain ⟨X,lx⟩ := ja_value_exists_l S K' k
      have yx : M.mem y X := by
        rcases jk with eq|jm
        · exact (ja_value_unique_l S K' (eq ▸ lt) lx) ▸ yt
        · have ko := lim.1.mem (ifn.output_mem_of_pairMember ik)
          exact ja_mono_l S K' (ko.transitive.memberSubset jm) lt lx y yt
      exact ⟨i,ir,(tab i ir c cr).mpr
        ⟨k,ik,X,lx,a,ar,b,br,x,ja_transitive_l S K' trS lx y yx x xy,y,yx,cp,ax,by',xy⟩⟩
    · rintro ⟨i,ir,ic⟩
      obtain ⟨_,_,_,_,a,ar,b,br,x,_,y,_,cp,ax,by',xy⟩ := (tab i ir c cr).mp ic
      exact (ee c cr).mpr ⟨a,b,x,y,ar,br,cp,ax,by',xy⟩
  have pres := gh_presented_of_pc Z real sub
    (gh_pc_congr Z ep fun c hc => (law c ((real.2 c).mpr (fn0_function_l K hc))).symm)
  exact ⟨E,P,F,pres,wc,edgeRead,edge,mark⟩

#print axioms gh_native_jensen_limit_names
#print axioms gh_native_jensen_limit_of_cofinal_rows
end UltimateL.Intro.RankMarker
