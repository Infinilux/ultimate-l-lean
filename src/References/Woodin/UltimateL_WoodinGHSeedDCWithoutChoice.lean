import UltimateL_WoodinGHRelativeDC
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
variable {M V : Structure.{0}} (Z : M.Models ZF) (C : V.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "D" => C

/-- Every ground sequence of reals has an internal sequence with exactly
the same graph on the shared real and natural-number carriers. -/
theorem gh_pull_real_sequence_zf (e : FullMap M V)
    {ω R : M.Domain} (real : Baire_d I ω R)
    (full : Baire_d (kp_pair_l (ZF.modelsKP C)) (e.map ω) (e.map R))
    {F : V.Domain} (fn : V.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP C)) F (e.map ω) (e.map R)) :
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
theorem gh_dc_of_full_reals_dc (e : FullMap M V)
    {ω R X L a : M.Domain} (real : Baire_d I ω R)
    (full : Baire_d (kp_pair_l (ZF.modelsKP C)) (e.map ω) (e.map R))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP C)) (e.map ω))
    (sub : M.MemberSubset X R) (ha : M.mem a X)
    (next : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.PairMember I x y L) :
    ∃ G, Dc_chain_d I ω X L a G := by
  let k := ZF.modelsKP Z
  have row {i x P : M.Domain} :
      Rd_entry_d (M := M) i x P ↔ Rd_entry_d (M := V) (e.map i) (e.map x) (e.map P) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) D.1 i x P
  have total x (hx : V.mem x (e.map X)) :
      ∃ y, V.mem y (e.map X) ∧ V.PairMember (kp_pair_l (ZF.modelsKP C)) x y (e.map L) := by
    obtain ⟨u,hu,rfl⟩ := (e.full X x).mp hx
    obtain ⟨v,hv,uv⟩ := next u hu
    exact ⟨e.map v,e.mem.mpr hv,row.mp uv⟩
  obtain ⟨F,fn,first,step⟩ := dc (e.map X) (e.map L) (e.map a)
    (e.mem.mpr ha) total
  have bigSub : V.MemberSubset (e.map X) (e.map R) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (e.full X x).mp hx
    exact e.mem.mpr (sub y hy)
  obtain ⟨G,gf,read⟩ := gh_pull_real_sequence_zf Z C e real full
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

end UltimateL.Intro.RankMarker
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded
variable {ω R A S X T a : M.Domain}

theorem gh_dc_via_hulls_dc {V : Structure.{0}} (C : V.Models ZF) (e : FullMap M V)
    (real : Baire_d J ω R) (full : Baire_d (kp_pair_l (ZF.modelsKP C)) (e.map ω) (e.map R))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP C)) (e.map ω))
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x) :
    Dc_d J ω := by
  intro X T a ax next
  obtain ⟨N,f,nx,an,ff,fo,serial⟩ := gh_serial_hull Z real sub seed all ax next
  obtain ⟨b,br,ba⟩ := fo a an
  obtainₛ P,pr,law := ⟪u, v ∈ R | ∃ x y, rd_entry0_sat_l(u,x,f) ∧ rd_entry0_sat_l(v,y,f) ∧
    rd_entry0_sat_l(x,y,T)⟫ using J
  have total u (ur : M.mem u R) : ∃ v, M.mem v R ∧ M.PairMember J u v P := by
    obtain ⟨x,xn,ux⟩ := ff.2.2 u ur
    obtain ⟨y,yn,xy⟩ := serial x xn
    obtain ⟨v,vr,vy⟩ := fo y yn
    exact ⟨v,vr,(law u v).mpr ⟨ur,vr,x,y,ux,vy,xy⟩⟩
  obtain ⟨g,gf,zero,step⟩ := gh_dc_of_full_reals_dc Z C e real full dc (fun _ h => h) br total
  obtainₛ h,hf,read := ⟪f ∘ g⟫ via gf, ff
  refine ⟨h,hf.mono_target_l J nx,?_,?_⟩
  · intro z empty
    have zb := zero z empty
    exact (read z a).mpr ⟨gf.input_mem_of_pairMember zb,b,zb,ba⟩
  · intro i j x y suc ix jy
    obtain ⟨_,u,iu,ux⟩ := (read i x).mp ix
    obtain ⟨_,v,jv,vy⟩ := (read j y).mp jy
    obtain ⟨_,_,x',y',ux',vy',xy⟩ := (law u v).mp (step i j u v suc iu jv)
    obtain rfl := ff.1.2 u x x' ux ux'
    obtain rfl := ff.1.2 v y y' vy vy'
    exact xy

theorem gh_relative_dc_of_dc {V : Structure.{0}} (C : V.Models ZF)
    {ω R A S : V.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP C)) ω R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP C)) ω) (sub : V.MemberSubset A R) (t : Seed (M := V) A R S) :
    let D := C
    let L := relativeModel D S
    let B := la_model_zf_l S D t.transitive
    ∀ w : L.Domain, L.IsOmega w → Dc_d (kp_pair_l (ZF.modelsKP B)) w := by
  intro D L B w hw
  have j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  let U := t.real D
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨u,hu⟩ := Wadge.reflect_reals D B j (r := U) real
  have eu : u = w := hu.1.eq_l B.1 hw
  subst u
  have eq : ω = e.map w := real.1.eq_l D.1 (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) hw)
  have full : Baire_d (kp_pair_l (ZF.modelsKP C)) (e.map w) (e.map U) := eq ▸ real
  obtain ⟨s,hs⟩ := seed_exists B a U
  apply gh_dc_via_hulls_dc B C e (A := a) hu full (eq ▸ dc) (fun y hy => sub y.val hy) hs
  have eqs : s.val = S := (hs.image D B j).unique D t
  have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
  rw [id]
  exact la_model_all_l D t.transitive

#print axioms gh_relative_dc_of_dc
end UltimateL.Intro.RankMarker
