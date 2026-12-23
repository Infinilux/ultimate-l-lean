import UltimateL_WoodinGHShortCutMatrix

/-! A single set-sized function in the β seed names all earlier parameters,
not merely one externally selected parameter at a time. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_collect_real_cut_matrix {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    (β R U : L.Domain) : ∃ G P : L.Domain, L.IsPowerSetOf P R ∧
    M.IsSetFunctionFromTo J (e.map G) (e.map β) (e.map P) ∧
    ∀ i Y, Rd_entry_d i Y (e.map G) → ∀ p, M.mem p Y ↔ M.mem p (e.map R) ∧ Rd_entry_d i p (e.map U) := by
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  obtain ⟨P,pow⟩ := ZF.exists_powerSet W R
  obtainₛ (point) G,fn,rd := ⟪i ∈ β ↦ Y ∈ P | ∀ p, p ∈ Y ↔ p ∈ R ∧ rd_entry0_sat_l(i,p,U)⟫ using I
  case value =>
    intro i _
    obtainₛ Y,yr := ⟪p ∈ R | rd_entry0_sat_l(i,p,U)⟫ via₀ k
    exact ⟨Y,(pow _).mpr (fun p yp => ((yr p).mp yp).1),yr,fun a av =>
      W.1.eq_of_same_members _ _ fun p => (yr p).trans (av p).symm⟩
  have fo : M.IsSetFunctionFromTo J (e.map G) (e.map β) (e.map P) :=
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fn
  refine ⟨G,P,pow,fo,?_⟩
  intro i Y iY p
  obtain ⟨j,_,rfl⟩ := (e.full β i).mp (fo.input_mem_of_pairMember iY)
  obtain ⟨a,_,rfl⟩ := (e.full P Y).mp (fo.output_mem_of_pairMember iY)
  have ed := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have raw := ((rd j a).mp ((ed j a G).mpr iY)).2
  constructor
  · intro py
    obtain ⟨q,qa,rfl⟩ := (e.full a _).mp py
    obtain ⟨qr,jq⟩ := (raw q).mp qa
    exact ⟨e.mem.mpr qr,(ed j q U).mp jq⟩
  · rintro ⟨pr,ip⟩
    obtain ⟨q,qr,rfl⟩ := (e.full R _).mp pr
    exact e.mem.mpr ((raw q).mpr ⟨qr,(ed j q U).mpr ip⟩)

include Z in
theorem gh_real_seed_monotone_param {R A B S V : M.Domain} (t : Seed (M:=M) B R S)
    (a : La_d S A) (v : Seed (M:=M) A R V) : ∀ {z}, La_d V z → La_d S z := by
  let W := la_model_zf_l S Z t.transitive
  let A' : (relativeModel Z S).Domain := ⟨A,a⟩
  obtain ⟨T,tt⟩ := seed_exists W A' (t.real Z)
  have eq := (tt.image Z W (la_inner_l Z t.transitive)).unique Z v
  exact fun {_} hz => la_seed_mono_l Z t.transitive (eq ▸ T.property) hz

set_option maxHeartbeats 2200000 in
theorem gh_local_norm_coherent_seed_family {w R θ κ β η F B S : M.Domain}
    (real : Baire_d J w R) (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η) (bi : M.mem β η) (bk : M.MemberSubset β κ)
    (each : ∀ i, M.mem i κ → ∃ Y, GhPresented Z w R θ Y ∧ ∀ p, M.mem p R →
      ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y → (M.mem p Y ↔ GhCutLess (M:=M) η F i x y))
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S) (test : ∀ p, M.mem p R →
      ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y → (M.mem p B ↔ GhCutLess (M:=M) η F β x y)) :
    ∃ G P, La_d S G ∧ La_d S P ∧ M.IsSetFunctionFromTo J G β P ∧
      ∀ i, M.mem i β → ∀ Y, Rd_entry_d i Y G →
        GhPresented Z w R θ Y ∧ La_d S Y ∧ (∀ V, Seed (M:=M) Y R V → ∀ z, La_d V z → La_d S z) ∧
        ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
          (M.mem p Y ↔ GhCutLess (M:=M) η F i x y) := by
  obtain ⟨U,us,_,rows⟩ := gh_one_named_cut_matrix Z real ord fn onto bi br t test
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let β' : L.Domain := ⟨β,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive (ord.mem bi)⟩
  let u : L.Domain := ⟨U,us⟩
  obtain ⟨G,P,_,fnG,read⟩ := gh_collect_real_cut_matrix Z W e β' (t.real Z) u
  refine ⟨G.val,P.val,G.property,P.property,fnG,?_⟩
  intro i ib Y iY
  obtain ⟨y,_,rfl⟩ := (e.full P Y).mp (fnG.output_mem_of_pairMember iY)
  have law := read i (e.map y) iY
  have eqv p (pr : M.mem p R) x (xr : M.mem x R) y' (yr : M.mem y' R) (sp : GhSplit Z w p x y') :=
    (law p).trans ((and_iff_right pr).trans (rows i ib p pr x xr y' yr sp))
  refine ⟨?_,y.property,fun V v z zv => gh_real_seed_monotone_param Z t y.property v zv,eqv⟩
  obtain ⟨Y,pres,yr⟩ := each i (bk _ ib)
  have subY : M.MemberSubset Y R := by
    obtain ⟨_,_,_,_,_,_,acc⟩ := pres
    exact fun p pb => ((acc p).mp pb).1
  have same : e.map y = Y := Z.1.eq_of_same_members _ _ fun p => by
    by_cases pr : M.mem p R
    · obtain ⟨l,r,coords,split⟩ := gh_coordinates_split Z real
      have pf := fn0_of_function_l K ((real.2 p).mp pr)
      have lr := (real.2 _).mpr (fn0_function_l K (coords.1.2.2 p pf))
      have rr := (real.2 _).mpr (fn0_function_l K (coords.2.1.2.2 p pf))
      exact (eqv p pr _ lr _ rr (split p pf)).trans (yr p pr _ lr _ rr (split p pf)).symm
    · exact ⟨fun py => (pr ((law _).mp py).1).elim,fun pY => (pr (subY p pY)).elim⟩
  exact same.symm ▸ pres

#print axioms gh_collect_real_cut_matrix
#print axioms gh_real_seed_monotone_param
#print axioms gh_local_norm_coherent_seed_family
end UltimateL.Intro.RankMarker
