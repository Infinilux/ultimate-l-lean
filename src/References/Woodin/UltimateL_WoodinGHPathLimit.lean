import UltimateL_WoodinGHPathSeparate

/-! Read both coordinates at the limit. The tree only checks
finite segments, and the rank inequalities are preserved by the
finite persistence of the edge bits. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (out : ∀ b, Fn0_d w w b → ∀ x, Rd_entry_d (M:=M) b x L ↔ x = l b)
    (code : ∀ b, Fn0_d w w b → ∀ u, Rd_entry_d (M:=M) b u U ↔ u = d b)

variable (graph : ∀ z x, Rd_entry_d (M:=M) z x B ↔ GhRankedPath (M:=M) w κ P δ A G T f g L U z x)

include words in
theorem gh_path_branch_limit (approx : ∀ n, M.mem n w →
    ∃ u, GhNear (M:=M) n y u ∧ Branch_d G T u) : Branch_d G T y := by
  intro t tg ty
  obtain ⟨n,nw,tf⟩ := (words t).mp tg
  obtain ⟨u,near,br⟩ := approx n nw
  apply br t tg
  intro p pt
  obtain ⟨i,hi,a,_,pair⟩ := (fn0_of_function_l K tf).1 p pt
  obtain ⟨q,same,qu⟩ := (near i hi a).mp ⟨p,pair,ty p pt⟩
  exact J.unique same pair ▸ qu

include hw pr outer words co out code graph in
set_option maxHeartbeats 1800000 in
theorem gh_ranked_path_limit : GhPathLimit (M:=M) w A B := by
  intro z zf appr
  obtain ⟨y,r,yf,rf,yr⟩ := gh_unpack Z outer zf
  obtain ⟨b,c,bf,cf,bc⟩ := gh_unpack Z pr yf
  have near (n) (nw : M.mem n w) :
      ∃ y' b' r', GhNear (M:=M) n y y' ∧ Branch_d G T y' ∧
        Fn0_d w w b' ∧ GhNear (M:=M) n b b' ∧ GhNear (M:=M) n r r' ∧
        GhPathRanks (M:=M) f g (d b') r' := by
    obtain ⟨t,x,tx,same⟩ := appr n nw
    obtain ⟨_,y',r',b',c',yf',rf',yr',bf',cf',bc',br,_,ranks⟩ :=
      (gh_ranked_path_read co out code graph).mp tx
    obtain ⟨yy,rr⟩ := gh_path_unpair Z yf rf yr yf' rf' yr' same
    exact ⟨y',b',r',yy,br,bf',(gh_path_unpair Z bf cf bc bf' cf' bc' yy).1,rr,ranks⟩
  refine ⟨l b,(gh_ranked_path_read co out code graph).mpr
    ⟨zf,y,r,b,c,yf,rf,yr,bf,cf,bc,?_,rfl,?_⟩⟩
  · apply gh_path_branch_limit Z words
    intro n nw
    obtain ⟨y',_,_,yy,br,_⟩ := near n nw
    exact ⟨y',yy,br⟩
  apply gh_path_rank_limit Z hw co.2.1 bf rf
  intro n nw
  obtain ⟨_,b',r',_,_,yes⟩ := near n nw
  exact ⟨b',r',yes⟩

#print axioms gh_path_branch_limit
#print axioms gh_ranked_path_limit
end UltimateL.Intro.RankMarker
