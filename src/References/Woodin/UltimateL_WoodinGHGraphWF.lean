import UltimateL_WoodinGHFullReals

/-! Recognize well-founded real-name graphs in the relative model.
Quantify over a single packed real for a potential descending chain.
Dependent choice is used only in the surrounding ZFC model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- A chain test bounded by the actual reals and the natural numbers. -/
def GhNoRealChain (ω f g R P : M.Domain) : Prop :=
  ∀ c, M.mem c R → ¬ ∀ i j a b, M.mem i ω → M.mem j ω → M.mem a R → M.mem b R →
    M.SuccessorOf j i → GhPackedRow ω f g c i a → GhPackedRow ω f g c j b →
      Rd_entry_d b a P

include Z in
theorem gh_no_real_chain {ω f g R P : M.Domain} (real : Baire_d J ω R)
    (idx : Kc_index_d J ω f g) (wf : Wf_rel_d R P) : GhNoRealChain (M := M) ω f g R P := by
  intro c cr bad
  obtain ⟨F,fn,read⟩ := gh_decode_packed_chart Z real idx
    (fn0_of_function_l (ZF.modelsKP Z) ((real.2 c).mp cr))
  apply wf_no_desc_l Z real.1 wf (fn0_of_function_l (ZF.modelsKP Z) fn)
  intro i j a b succ ia jb
  obtain ⟨iw,ai⟩ := (read i a).mp ia
  obtain ⟨jw,bj⟩ := (read j b).mp jb
  exact bad i j a b iw jw (fn.output_mem_of_pairMember ia) (fn.output_mem_of_pairMember jb)
    succ ai bj

include Z in
theorem gh_wf_of_no_real_chain {V : Structure.{0}} (C : V.Models ZFC)
    (e : FullMap M V) {ω f g R P : M.Domain} (real : Baire_d J ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R)) (idx : Kc_index_d J ω f g)
    (test : GhNoRealChain (M := M) ω f g R P) : Wf_rel_d R P := by
  let D := ZFC.models_zf_l C
  let k := ZF.modelsKP Z
  have up := idx.image_l Z D e.map e.inj e.full real.1
  have wf : Wf_rel_d (e.map R) (e.map P) := by
    apply wf_of_no_desc_l D (ZFC.dc_l (pairs C) C full.1)
    intro F fn bad
    obtain ⟨a,ar,read⟩ := gh_encode_packed_chart D full up (fn0_function_l (ZF.modelsKP D) fn)
    obtain ⟨c,cr,rfl⟩ := (e.full R a).mp ar
    have move (i x) (iw : M.mem i ω) (row : GhPackedRow ω f g c i x) :
        Rd_entry_d (e.map i) (e.map x) F := by
      let ρ : Env M 6 := ⟨fun j => [ω,f,g,c,i,x].get j,fun _ => ω⟩
      refine (read _ _).mpr ⟨e.mem.mpr iw,?_⟩
      exact (ghPackedRow_sat_l D.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)
        (.bound 3) (.bound 4) (.bound 5)).mp
        ((delta0_image_l e.map e.inj e.full (ghPackedRow_delta ..) ρ).mp
          ((ghPackedRow_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
            (.bound 4) (.bound 5)).mpr row))
    apply test c cr
    intro i j x y iw jw _ _ succ ix jy
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) D.1 y x P).mpr
      (bad _ _ _ _ (image_successor_l (hEN := D.1) e.map e.inj e.full Z.1 succ)
        (move i x iw ix) (move j y jw jy))
  rintro A sub ⟨a,ha⟩
  have inc : V.MemberSubset (e.map A) (e.map R) := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := (e.full A x).mp hx
    exact e.mem.mpr (sub b hb)
  obtain ⟨y,hy,least⟩ := wf (e.map A) inc ⟨e.map a,e.mem.mpr ha⟩
  obtain ⟨b,hb,rfl⟩ := (e.full A y).mp hy
  exact ⟨b,hb,fun x hx xb => least _ (e.mem.mpr hx)
    ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) D.1 x b P).mp xb)⟩

#print axioms gh_no_real_chain
#print axioms gh_wf_of_no_real_chain
end UltimateL.Intro.RankMarker
