import UltimateL_WoodinGHFullReals

/-! Dependent choice on the real carrier of a full same-real submodel.
Only the surrounding model uses DC. Pack its actual witness into one
real; the original relation and the unpacked witness remain internal
to the submodel. No DC for sets of subsets of reals is inferred. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M V : Structure.{0}} (Z : M.Models ZF) (C : V.Models ZFC)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "D" => ZFC.models_zf_l C

/-- Every ground sequence of reals has an internal sequence with exactly
the same graph on the shared real and natural-number carriers. -/
theorem gh_pull_real_sequence (e : FullMap M V)
    {ω R : M.Domain} (real : Baire_d I ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R))
    {F : V.Domain} (fn : V.IsSetFunctionFromTo (pairs C) F (e.map ω) (e.map R)) :
    ∃ G, M.IsSetFunctionFromTo I G ω R ∧
      ∀ i x, M.mem i ω → (Rd_entry_d (M := M) i x G ↔ Rd_entry_d (M := V) (e.map i) (e.map x) F) := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  have up := idx.image_l Z D e.map e.inj e.full real.1
  obtain ⟨a,ar,read⟩ := gh_encode_packed_chart D full up fn
  obtain ⟨b,br,rfl⟩ := (e.full R a).mp ar
  obtain ⟨G,gf,rows⟩ := gh_decode_packed_chart Z real idx
    (fn0_of_function_l (ZF.modelsKP Z) ((real.2 _).mp br))
  refine ⟨G,gf,fun i x iw => (rows i x).trans ?_⟩
  let ρ : Env M 6 := ⟨fun j => [ω,f,g,b,i,x].get j,fun _ => ω⟩
  have lifted : GhPackedRow ω f g b i x ↔
      GhPackedRow (e.map ω) (e.map f) (e.map g) (e.map b) (e.map i) (e.map x) :=
    (ghPackedRow_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)
      (.bound 3) (.bound 4) (.bound 5)).symm.trans
      ((delta0_image_l e.map e.inj e.full (ghPackedRow_delta ..) ρ).trans
        (ghPackedRow_sat_l D.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)
          (.bound 3) (.bound 4) (.bound 5)))
  exact ((and_iff_right iw).trans (lifted.trans (and_iff_right (e.mem.mpr iw)).symm)).trans
    (read _ _).symm

/-- The exact real-dependent-choice witness is available in the submodel.
This statement concerns its native `ω`, with no use of standardness. -/
theorem gh_dc_of_full_reals (e : FullMap M V)
    {ω R X L a : M.Domain} (real : Baire_d I ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R))
    (sub : M.MemberSubset X R) (ha : M.mem a X)
    (next : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.PairMember I x y L) :
    ∃ G, Dc_chain_d I ω X L a G := by
  let k := ZF.modelsKP Z
  have row {i x P : M.Domain} :
      Rd_entry_d (M := M) i x P ↔ Rd_entry_d (M := V) (e.map i) (e.map x) (e.map P) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) D.1 i x P
  have total x (hx : V.mem x (e.map X)) :
      ∃ y, V.mem y (e.map X) ∧ V.PairMember (pairs C) x y (e.map L) := by
    obtain ⟨u,hu,rfl⟩ := (e.full X x).mp hx
    obtain ⟨v,hv,uv⟩ := next u hu
    exact ⟨e.map v,e.mem.mpr hv,row.mp uv⟩
  obtain ⟨F,fn,first,step⟩ := ZFC.dc_l (pairs C) C full.1 (e.map X) (e.map L) (e.map a)
    (e.mem.mpr ha) total
  have bigSub : V.MemberSubset (e.map X) (e.map R) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (e.full X x).mp hx
    exact e.mem.mpr (sub y hy)
  obtain ⟨G,gf,read⟩ := gh_pull_real_sequence Z C e real full
    (F := F) ⟨fn.1,fn.2.1,fun i hi => by
      obtain ⟨x,hx,ix⟩ := fn.2.2 i hi
      exact ⟨x,bigSub x hx,ix⟩⟩
  refine ⟨G,⟨gf.1,gf.2.1,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,ix⟩ := gf.2.2 i hi
    exact ⟨x,e.mem.mp (fn.output_mem_of_pairMember ((read i x hi).mp ix)),ix⟩
  · intro n empty
    obtain ⟨z,ze,zw⟩ := real.1.1.1
    have eq : n = z := Z.1.eq_of_same_members n z (fun x => iff_of_false (empty x) (ze x))
    subst n
    apply (read z a zw).mpr
    exact first _ (fun x hx => by
      obtain ⟨y,hy,_⟩ := (e.full z x).mp hx
      exact ze y hy)
  · intro i j x y s ix jy
    exact row.mpr (step _ _ _ _ (image_successor_l (hEN := D.1) e.map e.inj e.full Z.1 s)
      ((read i x (gf.input_mem_of_pairMember ix)).mp ix)
      ((read j y (gf.input_mem_of_pairMember jy)).mp jy))

#print axioms gh_pull_real_sequence
#print axioms gh_dc_of_full_reals
end UltimateL.Intro.RankMarker
