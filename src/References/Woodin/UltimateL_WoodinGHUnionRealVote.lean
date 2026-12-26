import UltimateL_WoodinGHUnionFullMartin

/-! No choice of large sets is needed to concentrate a real-valued map. For each coordinate take the whole fiber of the unique winning digit. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


variable (rcc : Rcc_d J w R)

variable (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)

include real ultra cc in
theorem gh_union_large_digit (au : M.mem A U) (fn : M.IsSetFunctionFromTo J F A R)
    (iw : M.mem i w) :
    ∃ j, M.mem j w ∧ ∃ B, M.mem B U ∧ ∀ a, M.mem a B →
      M.mem a A ∧ ∃ x, Rd_entry_d a x F ∧ Rd_entry_d i j x := by
  obtainₛ V,v := ⟪A ∪ w⟫
  obtainₛ G,_rel,h := ⟪a,j ∈ V | a ∈ A ∧ ∃ x, rd_entry0_sat_l(a,x,F) ∧ rd_entry0_sat_l(i,j,x)⟫ using J
  have total a (aa : M.mem a A) : ∃ j, M.mem j w ∧ Rd_entry_d a j G := by
    obtain ⟨x,xr,ax⟩ := fn.2.2 a aa
    obtain ⟨j,jw,ij⟩ := ((real.2 x).mp xr).2.2 i iw
    exact ⟨j,jw,(h a j).mpr ⟨(v a).mpr (.inl aa),(v j).mpr (.inr jw),aa,x,ax,ij⟩⟩
  obtain ⟨j,jw,B,bu,test⟩ := gh_stable_digit Z ultra cc au total
  exact ⟨j,jw,B,bu,fun a ab => ((h a j).mp (test a ab)).2.2⟩

include real ultra cc in
set_option maxHeartbeats 2300000 in
theorem gh_union_real_vote (au : M.mem A U) (fn : M.IsSetFunctionFromTo J F A R) :
    ∃ x B, M.mem B U ∧ ∀ a, M.mem a B → M.mem a A ∧ Rd_entry_d a x F := by
  obtainₛ (point) g,gf,read := ⟪i ∈ w ↦ E ∈ U | E ∈ U ∧ ∃ j ∈ w, ∀ a, a ∈ E ↔ a ∈ A ∧
    ∃ x, rd_entry0_sat_l(a,x,F) ∧ rd_entry0_sat_l(i,j,x)⟫ using J
  case total =>
    intro i iw
    obtain ⟨j,jw,B,bu,hit⟩ := gh_union_large_digit Z real ultra cc au fn iw
    obtainₛ E,e := ⟪a ∈ A | ∃ x, rd_entry0_sat_l(a,x,F) ∧ rd_entry0_sat_l(i,j,x)⟫ using J
    have eu := ultra.1.2.2.1 B E bu (fun a ab => (e a).mpr (hit a ab))
      (fun a ae => ultra.1.1 A au a ((e a).mp ae).1)
    exact ⟨E,eu,j,jw,e⟩
  case unique =>
    rintro i _ B C ⟨bu,j,_,b⟩ ⟨cu,k,_,c⟩
    obtain ⟨L,lu,lb,lc⟩ := ultra.1.2.2.2 B C bu cu
    obtain ⟨a,al⟩ := ultra.2.1 L lu
    obtain ⟨_,x,ax,ij⟩ := (b a).mp (lb a al)
    obtain ⟨_,y,ay,ik⟩ := (c a).mp (lc a al)
    obtain rfl := fn.1.2 a x y ax ay
    obtain rfl := ((real.2 x).mp (fn.output_mem_of_pairMember ax)).1.2 i j k ij ik
    exact Z.1.eq_of_same_members _ _ fun z => (b z).trans (c z).symm
  obtain ⟨C,cu,meet⟩ := gh_countable_meet Z ultra cc (fn0_of_function_l K gf)
  obtain ⟨B,bu,ba,bc⟩ := ultra.1.2.2.2 A C au cu
  obtain ⟨a,ab⟩ := ultra.2.1 B bu
  obtain ⟨x,xr,ax⟩ := fn.2.2 a (ba a ab)
  refine ⟨x,B,bu,?_⟩
  intro b bb
  obtain ⟨y,yr,by'⟩ := fn.2.2 b (ba b bb)
  have fx := (real.2 x).mp xr
  have fy := (real.2 y).mp yr
  have eq : x = y := by
    apply fx.1.1.eq_of_pairMember_iff Z.1 fy.1.1
    intro i k
    by_cases iw : M.mem i w
    · obtain ⟨E,_,ie⟩ := gf.2.2 i iw
      obtain ⟨_,_,j,_,law⟩ := (read i E).mp ie
      obtain ⟨_,u,au',iu⟩ := (law a).mp (meet a (bc a ab) i E ie)
      obtain ⟨_,v,bv,iv⟩ := (law b).mp (meet b (bc b bb) i E ie)
      obtain rfl := fn.1.2 a x u ax au'
      obtain rfl := fn.1.2 b y v by' bv
      exact ⟨fun h => fx.1.2 _ _ _ iu h ▸ iv,fun h => fy.1.2 _ _ _ iv h ▸ iu⟩
    exact ⟨fun h => (iw (fx.input_mem_of_pairMember h)).elim,
      fun h => (iw (fy.input_mem_of_pairMember h)).elim⟩
  exact ⟨ba b bb,eq.symm ▸ by'⟩

#print axioms gh_union_large_digit
#print axioms gh_union_real_vote
end UltimateL.Intro.RankMarker
