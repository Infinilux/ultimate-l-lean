import UltimateL_WoodinGHSteelMatchedFirstRead
import UltimateL_WoodinGHSteelFreshQueryTransport

/-! Exact Case 1 constant rows in the raw rank cut. No elementarity
of the rank cut for arbitrary formulas is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w m W P U b V K η L α : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C w m W P U b V K η L α G)
variable (a : GhSteelMatchedSymmetricCollapse C h)
local_alias "N" => cr_structure_l C h
local_alias "ZN" => ZFC.models_zf_l (cr_models_zfc_l C h)
local_alias "j" => ghSteelCofinalImage C h
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (ft_order_l Z h.carrier h.order) Z h.generic
local_alias "F" => a.outer
local_alias "Cut" => rt_model_l a.rawCut a.nonemptyCut
local_alias "ZC" => ZFC.models_zf_l a.native
local_alias "H" => extension_l M Z a.carrier a.order a.carrier a.collapse
local_alias "CH" => preserves_zfc_l (a.product.order_l Z) C a.gen
local_alias "ZH" => ZFC.models_zf_l CH
local_alias "IH" => kp_pair_l (ZF.modelsKP ZH)
local_alias "inc" => ghSteelCommonCutInclusion C h a

/-- The raw cofinal image of the ground complete real set is
literally the all-real object of the native rank cut. -/
theorem gh_case1_raw_cut_real_set {R : M.Domain} (real : Baire_d I w R) (rW : M.mem R W) :
    a.rawReals.val = j R := by
  have hR : N.mem (j R) a.rawCut :=
    (cr_image_member_l C h (gh_steel_cofinal_image C h R) a.rawCutImage).mpr rW
  let r : Cut.Domain := ⟨j R,hR⟩
  have rw' : a.rawOmega.val = j w := gh_steel_common_cut_omega C h a
  have realN := gh_steel_cofinal_baire C h real
  have eq : a.rawReals = r := by
    apply ZC.1.eq_of_same_members
    intro x
    have fx : Cut.mem x a.rawReals ↔ Fn0_d a.rawOmega a.rawOmega x :=
      (a.cutBaire.2 x).trans ⟨fn0_of_function_l (ZF.modelsKP ZC),fn0_function_l (ZF.modelsKP ZC)⟩
    have fy : Cut.mem x r ↔ Fn0_d a.rawOmega a.rawOmega x := by
      change N.mem x.val (j R) ↔ _
      have tf : N.mem x.val (j R) ↔ Fn0_d a.rawOmega.val a.rawOmega.val x.val :=
        (realN.2 x.val).trans (by rw [rw']; exact ⟨fn0_of_function_l (ZF.modelsKP ZN),fn0_function_l (ZF.modelsKP ZN)⟩)
      exact tf.trans ((rq_fn_image_l ZC ZN inc.map inc.inj inc.full _ _ _).symm)
    exact fx.trans fy.symm
  exact congrArg Subtype.val eq

/-- Literal entry transport along the actual cofinal ground image. -/
theorem gh_case1_constant_entries (i k p : M.Domain) :
    Rd_entry_d i k p ↔ Rd_entry_d (M:=N) (j i) (j k) (j p) := by
  let ρ : Env M 3 := ⟨fun l => [i,k,p].get l,fun _ => i⟩
  let σ : Env N 3 := image_env_l j ρ
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  exact (rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((cr_ground_elementary_l C h φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) ρ σ
      (fun l => gh_steel_cofinal_image C h (ρ.bound l))).trans
      (rd_entry0_sat_l ZN.1 σ (.bound 0) (.bound 1) (.bound 2)))

private theorem gh_acc_pair {x y p : M.Domain} (hx : Acc M.mem x) (hy : Acc M.mem y)
    (pair : Pair_d M p x y) : Acc M.mem p :=
  ⟨p,fun u up => ((pair u).mp up).elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ hy)⟩

private theorem gh_acc_kpair {x y p : M.Domain} (hx : Acc M.mem x) (hy : Acc M.mem y)
    (pair : KPair_d M p x y) : Acc M.mem p := by
  obtain ⟨s,t,hs,ht,hp⟩ := pair
  have hss : Acc M.mem s := ⟨s,fun z hz => ((hs z).mp hz).symm ▸ hx⟩
  exact gh_acc_pair hss (gh_acc_pair hx hy ht) hp

private theorem gh_acc_real {p : M.Domain} (std : Acc M.mem w) (fn : Fn0_d w w p) :
    Acc M.mem p := by
  refine ⟨p,fun q qp => ?_⟩
  obtain ⟨x,xw,y,yw,xy⟩ := fn.1 q qp
  exact gh_acc_kpair (std.inv xw) (std.inv yw) xy

/-- Every ground real is represented by its own cofinal constant
image in the rank cut, and its literal checked image agrees with
the ordinary collapse. -/
theorem gh_case1_cut_constant_real {R p : M.Domain} (real : Baire_d I w R) (rW : M.mem R W)
    (std : Acc M.mem w) (fn : Fn0_d w w p) :
    ∃ q : Cut.Domain, Cut.mem q a.rawReals ∧ q.val = j p ∧
      a.j.map (a.lift.map q) = a.l.map (a.k.map p) := by
  have rEq := gh_case1_raw_cut_real_set C h a real rW
  have wEq := gh_steel_common_cut_omega C h a
  have pr : M.mem p R := (real.2 p).mpr (fn0_function_l (ZF.modelsKP Z) fn)
  have raw : N.mem (j p) a.rawReals.val := rEq.symm ▸ (gh_steel_cofinal_mem C h).mpr pr
  let q : Cut.Domain := ⟨j p,gh_steel_common_cut_trans C h a _ a.rawReals.property _ raw⟩
  have qR : Cut.mem q a.rawReals := raw
  have fq : Fn0_d a.rawOmega a.rawOmega q := fn0_of_function_l (ZF.modelsKP ZC) ((a.cutBaire.2 q).mp qR)
  have fe : Fn0_d (a.e.map w) (a.e.map w) (a.e.map p) :=
    fn0_of_function_l (ZF.modelsKP ZE) (image_function_l a.e.map a.e.inj a.e.full (fn0_function_l (ZF.modelsKP Z) fn))
  have fl : Fn0_d (a.e.map w) (a.e.map w) (a.lift.map q) := a.cutOmega ▸
    (rq_fn_image_l ZC ZE a.lift.map a.lift.inj a.lift.full _ _ _).mp fq
  have row i k (iw : M.mem i w) (kw : M.mem k w) :
      Rd_entry_d (a.e.map i) (a.e.map k) (a.e.map p) ↔
      Rd_entry_d (a.e.map i) (a.e.map k) (a.lift.map q) := by
    let x := ghSteelCommonCutNat C h a i iw
    let y := ghSteelCommonCutNat C h a k kw
    have hx := gh_steel_common_cut_nat C h a i iw (std.inv iw)
    have hy := gh_steel_common_cut_nat C h a k kw (std.inv kw)
    have read := (image_entry_iff_l a.e.map a.e.inj a.e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1 i k p).symm
    have cut := image_entry_iff_l inc.map inc.inj inc.full (KP.exists_pair (ZF.modelsKP ZC)) ZN.1 x y q
    have lift := image_entry_iff_l a.lift.map a.lift.inj a.lift.full (KP.exists_pair (ZF.modelsKP ZC)) ZE.1 x y q
    rw [hx,hy] at lift
    exact read.trans ((gh_case1_constant_entries C h i k p).trans (cut.symm.trans lift))
  have eq : a.e.map p = a.lift.map q := by
    apply (fn0_function_l (ZF.modelsKP ZE) fe).1.1.eq_of_pairMember_iff ZE.1
      (fn0_function_l (ZF.modelsKP ZE) fl).1.1
    intro x y
    constructor
    · intro xy
      obtain ⟨i,iw,rfl⟩ := (a.e.full w x).mp (fe.bound_l xy).1
      obtain ⟨k,kw,rfl⟩ := (a.e.full w y).mp (fe.bound_l xy).2
      exact (row i k iw kw).mp xy
    · intro xy
      obtain ⟨i,iw,rfl⟩ := (a.e.full w x).mp (fl.bound_l xy).1
      obtain ⟨k,kw,rfl⟩ := (a.e.full w y).mp (fl.bound_l xy).2
      exact (row i k iw kw).mpr xy
  exact ⟨q,qR,rfl,(congrArg a.j.map eq.symm).trans (a.sameChecks p (gh_acc_real std fn)).symm⟩

#print axioms gh_case1_raw_cut_real_set
#print axioms gh_case1_cut_constant_real

/-- Canonical natural-pair decoder graphs are unique once their
actual natural-number object is specified. -/
private theorem gh_case1_index_unique {D : Structure.{u}} (ZD : D.Models ZF)
    {w f g f' g' : D.Domain}
    (a : Kc_index_d (kp_pair_l (ZF.modelsKP ZD)) w f g)
    (b : Kc_index_d (kp_pair_l (ZF.modelsKP ZD)) w f' g') : f=f' ∧ g=g' := by
  let I := kp_pair_l (ZF.modelsKP ZD)
  let K := ZF.modelsKP ZD
  have both k i j : (Rd_entry_d k i f ∧ Rd_entry_d k j g) ↔
      (Rd_entry_d k i f' ∧ Rd_entry_d k j g') := (a.read k i j).trans (b.read k i j).symm
  have lf : f=f' := by
    apply (fn0_function_l K a.fst).1.1.eq_of_pairMember_iff ZD.1 (fn0_function_l K b.fst).1.1
    intro k i
    constructor
    · intro ki
      obtain ⟨j,_,kj⟩ := a.snd.2.1 k (a.fst.bound_l ki).1
      exact ((both k i j).mp ⟨ki,kj⟩).1
    · intro ki
      obtain ⟨j,_,kj⟩ := b.snd.2.1 k (b.fst.bound_l ki).1
      exact ((both k i j).mpr ⟨ki,kj⟩).1
  have lg : g=g' := by
    apply (fn0_function_l K a.snd).1.1.eq_of_pairMember_iff ZD.1 (fn0_function_l K b.snd).1.1
    intro k j
    constructor
    · intro kj
      obtain ⟨i,_,ki⟩ := a.fst.2.1 k (a.snd.bound_l kj).1
      exact ((both k i j).mp ⟨ki,kj⟩).2
    · intro kj
      obtain ⟨i,_,ki⟩ := b.fst.2.1 k (b.snd.bound_l kj).1
      exact ((both k i j).mpr ⟨ki,kj⟩).2
  exact ⟨lf,lg⟩

/-- The literal relative seed is transported along the actual ground
elementary image, using its original pair and transitive closure. -/
private theorem gh_case1_seed_constant {A R S : M.Domain} (seed : Seed A R S) :
    Seed (M:=N) (j A) (j R) (j S) := by
  let ρ : Env M 3 := ⟨fun i => [A,R,S].get i,fun _ => A⟩
  let σ : Env N 3 := image_env_l j ρ
  let φ : Formula 1 3 := ghSteelRealSeed_m (.bound 0) (.bound 1) (.bound 2)
  have move := cr_ground_elementary_l C h φ (ghSteelRealSeed_m_freeClosed _ _ _ rfl rfl rfl)
    ρ σ (fun i => gh_steel_cofinal_image C h (ρ.bound i))
  exact (ghSteelRealSeed_sat_l ZN.1 σ (.bound 0) (.bound 1) (.bound 2)).mp
    (move.mp ((ghSteelRealSeed_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr seed))

/-- Exact coding indices in both matched models. The cut indices
are their literal raw constants, not arbitrary HC-code maps. -/
theorem gh_case1_align_indices {R f g : M.Domain}
    (real : Baire_d I w R) (rW : M.mem R W) (std : Acc M.mem w) (idx : Kc_index_d I w f g) :
    ∃ f₀ g₀ : Cut.Domain, f₀.val = j f ∧ g₀.val = j g ∧
      a.j.map (a.lift.map f₀) = a.l.map (a.k.map f) ∧
      a.j.map (a.lift.map g₀) = a.l.map (a.k.map g) ∧
      Kc_index_d (kp_pair_l (ZF.modelsKP ZC)) a.rawOmega f₀ g₀ ∧
      Kc_index_d IH (a.k.map w) (a.k.map f) (a.k.map g) := by
  obtain ⟨f₀,_,fe,fc⟩ := gh_case1_cut_constant_real C h a real rW std idx.fst
  obtain ⟨g₀,_,ge,gc⟩ := gh_case1_cut_constant_real C h a real rW std idx.snd
  obtain ⟨f',g',idx'⟩ := kc_index_exists_l ZC a.cutBaire.1
  let c := a.lift.composed a.j
  have idxH := Kc_index_d.image_l Z ZH a.k.map a.k.inj a.k.full h.omega idx
  have omegaH := image_omega_kp_l a.k.map a.k.inj a.k.full Z (ZF.modelsKP ZH) h.omega
  have idxF := Kc_index_d.image_l ZH a.zouter a.l.map a.l.inj a.l.full omegaH idxH
  have idxCF := Kc_index_d.image_l ZC a.zouter c.map c.inj c.full a.cutBaire.1 idx'
  have ωeq : c.map a.rawOmega = a.l.map (a.k.map w) :=
    (congrArg a.j.map a.cutOmega).trans (a.sameChecks w std).symm
  rw [ωeq] at idxCF
  obtain ⟨ef,eg⟩ := gh_case1_index_unique a.zouter idxCF idxF
  have samef : f' = f₀ := c.inj (ef.trans fc.symm)
  have sameg : g' = g₀ := c.inj (eg.trans gc.symm)
  exact ⟨f₀,g₀,fe,ge,fc,gc,sameg ▸ samef ▸ idx',idxH⟩

#print axioms gh_case1_align_indices

/-- The ordinary (all-HC) and selected rows use the identical
matrix row A,C, followed by the original finite real parameters. -/
def ghCase1OrdinaryEnv {D : Structure} {n : Nat} (A C R w S : D.Domain)
    (p : Fin n → D.Domain) : Env D (n+6) :=
  ⟨Fin.cases A (Fin.cases R (Fin.cases w (Fin.cases S (Fin.cases A (Fin.cases C p))))),fun _ => A⟩

def ghCase1SelectedEnv {D : Structure} {n : Nat} (A C R w S o f g : D.Domain)
    (p : Fin n → D.Domain) : Env D (n+9) :=
  ⟨Fin.cases A (Fin.cases R (Fin.cases w (Fin.cases S
    (Fin.cases o (Fin.cases f (Fin.cases g (Fin.cases A (Fin.cases C p)))))))),fun _ => A⟩

/-- All parameters of the ordinary Case 1 query are aligned, not
only the predicate and real spaces. The same ordinary and selected
rows can therefore be used for witness extraction at the saved stage. -/
structure GhCase1AlignedRows {R A B S f g : M.Domain} {n : Nat} (p : Fin n → M.Domain) where
  A₀ : Cut.Domain
  B₀ : Cut.Domain
  A₁ : H.Domain
  B₁ : H.Domain
  S₀ : Cut.Domain
  S₁ : H.Domain
  o₀ : Cut.Domain
  o₁ : H.Domain
  f₀ : Cut.Domain
  g₀ : Cut.Domain
  p₀ : Fin n → Cut.Domain
  rawA : A₀.val = j A
  rawB : B₀.val = j B
  rawS : S₀.val = j S
  rawR : a.rawReals.val = j R
  rawp : ∀ i, (p₀ i).val = j (p i)
  seedCut : Seed B₀ a.rawReals S₀
  seedSym : Seed B₁ a.collapseReals S₁
  emptyCut : ∀ x, ¬ Cut.mem x o₀
  emptySym : ∀ x, ¬ H.mem x o₁
  zeroCut : Cut.mem o₀ a.rawOmega
  zeroSym : H.mem o₁ (a.k.map w)
  idxCut : Kc_index_d (kp_pair_l (ZF.modelsKP ZC)) a.rawOmega f₀ g₀
  idxSym : Kc_index_d IH (a.k.map w) (a.k.map f) (a.k.map g)
  sameA : a.j.map (a.lift.map A₀) = a.l.map A₁
  sameB : a.j.map (a.lift.map B₀) = a.l.map B₁
  sameS : a.j.map (a.lift.map S₀) = a.l.map S₁
  sameo : a.j.map (a.lift.map o₀) = a.l.map o₁
  samef : a.j.map (a.lift.map f₀) = a.l.map (a.k.map f)
  sameg : a.j.map (a.lift.map g₀) = a.l.map (a.k.map g)
  samep : ∀ i, a.j.map (a.lift.map (p₀ i)) = a.l.map (a.k.map (p i))

noncomputable def GhCase1AlignedRows.cutEnv {R A B S f g : M.Domain} {n : Nat} {p : Fin n → M.Domain}
    (r : GhCase1AlignedRows C h a (R:=R) (A:=A) (B:=B) (S:=S) (f:=f) (g:=g) p) : Env Cut (n+9) :=
  ghCase1SelectedEnv r.A₀ r.B₀ a.rawReals a.rawOmega r.S₀ r.o₀ r.f₀ r.g₀ r.p₀

noncomputable def GhCase1AlignedRows.symEnv {R A B S f g : M.Domain} {n : Nat} {p : Fin n → M.Domain}
    (r : GhCase1AlignedRows C h a (R:=R) (A:=A) (B:=B) (S:=S) (f:=f) (g:=g) p) : Env H (n+9) :=
  ghCase1SelectedEnv r.A₁ r.B₁ a.collapseReals (a.k.map w) r.S₁ r.o₁ (a.k.map f) (a.k.map g)
    (fun i => a.k.map (p i))

/-- Exact alignment of the finite row, with the actual matched
symmetric real set and ground omega object. -/
theorem GhCase1AlignedRows.row {R A B S f g : M.Domain} {n : Nat} {p : Fin n → M.Domain}
    (r : GhCase1AlignedRows C h a (R:=R) (A:=A) (B:=B) (S:=S) (f:=f) (g:=g) p)
    (std : Acc M.mem w) :
    ∀ i, a.j.map (a.lift.map ((r.cutEnv C h a).bound i)) = a.l.map ((r.symEnv C h a).bound i) := by
  have ωeq := (congrArg a.j.map a.cutOmega).trans (a.sameChecks w std).symm
  exact Fin.cases r.sameA (Fin.cases a.sameRealSet.symm (Fin.cases ωeq (Fin.cases r.sameS
      (Fin.cases r.sameo (Fin.cases r.samef (Fin.cases r.sameg (Fin.cases r.sameA (Fin.cases r.sameB r.samep))))))))

/-- Construct the complete actual rows from the two signed ground
pairs, rather than assume the two lifted sets or indexing rows. -/
theorem gh_case1_build_aligned_rows {R A B S f g κ₀ Q₀ X₀ T₀ U₀ κ₁ Q₁ X₁ T₁ U₁ : M.Domain}
    {n : Nat} (p : Fin n → M.Domain)
    (pairA : GroundPair Z w R A κ₀ Q₀ X₀ T₀ U₀)
    (pairB : GroundPair Z w R B κ₁ Q₁ X₁ T₁ U₁)
    (coverA : ∀ s : Cr_stage_m Z w η, Cr_force_cover_d (M:=M) s.conditions s.relation w Q₀ X₀ T₀ U₀)
    (coverB : ∀ s : Cr_stage_m Z w η, Cr_force_cover_d (M:=M) s.conditions s.relation w Q₁ X₁ T₁ U₁)
    (std : Acc M.mem w)
    (accA : Acc M.mem Q₀ ∧ Acc M.mem X₀ ∧ Acc M.mem T₀ ∧ Acc M.mem U₀)
    (accB : Acc M.mem Q₁ ∧ Acc M.mem X₁ ∧ Acc M.mem T₁ ∧ Acc M.mem U₁)
    (rW : M.mem R W) (aW : M.mem A W) (bW : M.mem B W)
    (subA : M.MemberSubset A R) (subB : M.MemberSubset B R)
    (seed : Seed B R S) (idx : Kc_index_d I w f g)
    (old : ∀ i, Fn0_d w w (p i)) :
    ∃ r : GhCase1AlignedRows C h a (R:=R) (A:=A) (B:=B) (S:=S) (f:=f) (g:=g) p,
      (∀ x, H.mem x r.A₁ ↔ H.mem x a.collapseReals ∧
        Tp_projection_d IH (a.k.map w) (a.k.map w) (a.k.map Q₀) (a.k.map X₀) (a.k.map T₀) x) ∧
      (∀ x, H.mem x a.collapseReals → (Tp_projection_d IH (a.k.map w) (a.k.map w)
        (a.k.map Q₀) (a.k.map X₀) (a.k.map U₀) x ↔ ¬H.mem x r.A₁)) ∧
      (∀ x, H.mem x r.B₁ ↔ H.mem x a.collapseReals ∧
        Tp_projection_d IH (a.k.map w) (a.k.map w) (a.k.map Q₁) (a.k.map X₁) (a.k.map T₁) x) ∧
      (∀ x, H.mem x a.collapseReals → (Tp_projection_d IH (a.k.map w) (a.k.map w)
        (a.k.map Q₁) (a.k.map X₁) (a.k.map U₁) x ↔ ¬H.mem x r.B₁)) := by
  obtain ⟨A₀,A₁,rawA,sameA,posA,negA⟩ :=
    gh_steel_construct_matched_signed_parameter C h a pairA coverA std accA.1 accA.2.1 accA.2.2.1 accA.2.2.2 aW subA
  obtain ⟨B₀,B₁,rawB,sameB,posB,negB⟩ :=
    gh_steel_construct_matched_signed_parameter C h a pairB coverB std accB.1 accB.2.1 accB.2.2.1 accB.2.2.2 bW subB
  obtain ⟨S₀,S₁,sc,sh,se⟩ := gh_steel_matched_first_seed C h a (A:=B₀) (A':=B₁) sameB
  have rawR := gh_case1_raw_cut_real_set C h a pairA.1 rW
  obtain ⟨s0,hp,tp⟩ := sc
  have seedN : Seed (M:=N) (inc.map B₀) (inc.map a.rawReals) (inc.map S₀) :=
    ⟨inc.map s0,image_pair_l inc.map inc.full hp,Tc_d.image_l (ZF.models_kpi_l ZC)
      (ZF.models_kpi_l ZN) inc.map inc.inj inc.full tp⟩
  have rawS : S₀.val = j S := by
    change Seed (M:=N) B₀.val a.rawReals.val S₀.val at seedN
    rw [rawB,rawR] at seedN
    exact seedN.unique ZN (gh_case1_seed_constant C h seed)
  obtain ⟨o₀,z₀,ow₀⟩ := a.cutBaire.1.1.1
  have omegaH := image_omega_kp_l a.k.map a.k.inj a.k.full Z (ZF.modelsKP ZH) h.omega
  obtain ⟨o₁,z₁,ow₁⟩ := omegaH.1.1
  let c := a.lift.composed a.j
  have oe : c.map o₀ = a.l.map o₁ := a.zouter.1.eq_of_same_members _ _ fun x => by
    exact ⟨fun hx => by obtain ⟨t,ht,_⟩ := (c.full o₀ x).mp hx; exact (z₀ t ht).elim,
      fun hx => by obtain ⟨t,ht,_⟩ := (a.l.full o₁ x).mp hx; exact (z₁ t ht).elim⟩
  obtain ⟨f₀,g₀,_,_,fe,ge,idxC,idxH⟩ := gh_case1_align_indices C h a pairA.1 rW std idx
  have points i := gh_case1_cut_constant_real C h a pairA.1 rW std (old i)
  obtain ⟨p₀,pp⟩ := Classical.axiomOfChoice points
  exact ⟨⟨A₀,B₀,A₁,B₁,S₀,S₁,o₀,o₁,f₀,g₀,p₀,rawA,rawB,rawS,rawR,
    (fun i => (pp i).2.1),⟨s0,hp,tp⟩,sh,z₀,z₁,ow₀,ow₁,idxC,idxH,
    sameA,sameB,se,oe,fe,ge,(fun i => (pp i).2.2)⟩,posA,negA,posB,negB⟩

#print axioms gh_case1_build_aligned_rows

/-- The saved first witness height is a genuine reachable element
of the native cut. Both existence and earlier nonexistence are
reflected to that *same* ordinal, not an arbitrary equal type. -/
theorem gh_case1_aligned_saved_stage {R A B S f g : M.Domain} {n : Nat} {p : Fin n → M.Domain}
    (r : GhCase1AlignedRows C h a (R:=R) (A:=A) (B:=B) (S:=S) (f:=f) (g:=g) p)
    (φ : HcTwoFormula 0) (std : Acc M.mem w)
    {β : M.Domain} (bound : M.mem β m) (wf : Acc M.mem β)
    (first : GhSteelSelectedFirstStage φ (r.symEnv C h a) (a.k.map β)) :
    ∃ β₀ : Cut.Domain, Cut.IsOrdinal β₀ ∧ a.lift.map β₀ = a.e.map β ∧
      a.j.map (a.lift.map β₀) = a.l.map (a.k.map β) ∧
      GhSteelSelectedFirstStage φ (r.cutEnv C h a) β₀ := by
  let c := a.lift.composed a.j
  obtain ⟨β₀,ob,eb,beq⟩ := a.old_ordinal C h bound wf
  have omegaH := image_omega_kp_l a.k.map a.k.inj a.k.full Z (ZF.modelsKP ZH) h.omega
  obtain ⟨Rall,baH⟩ := baire_exists_l IH ZH omegaH
  have subH : H.MemberSubset a.collapseReals Rall := fun x hx =>
    (baH.2 x).mpr (fn0_function_l (ZF.modelsKP ZH) (gh_steel_collapse_reals_are_reals C h a std hx))
  have dcC := ZFC.dc_l (kp_pair_l (ZF.modelsKP ZC)) a.native a.cutBaire.1
  have dcH := ZFC.dc_l IH CH omegaH
  have stageH := (gh_steel_selected_first_stage_image ZH a.zouter a.l φ (r.symEnv C h a)
    baH subH r.emptySym r.zeroSym r.idxSym dcH (a.k.map β)).mp first
  have envRow : (image_env_l c.map (r.cutEnv C h a)).bound =
      (image_env_l a.l.map (r.symEnv C h a)).bound := funext (r.row C h a std)
  have stageC : GhSteelSelectedFirstStage φ (image_env_l c.map (r.cutEnv C h a)) (c.map β₀) := by
    unfold GhSteelSelectedFirstStage at *
    rw [envRow,show c.map β₀ = a.l.map (a.k.map β) from beq]
    exact stageH
  have low := (gh_steel_selected_first_stage_image ZC a.zouter c φ (r.cutEnv C h a)
    a.cutBaire (fun _ q => q) r.emptyCut r.zeroCut r.idxCut dcC β₀).mpr stageC
  exact ⟨β₀,ob,eb,beq,low⟩

/-- Steel DMT 6.4 Case 1: ordinary theta in the original ground is
equivalent to the exact selected theta in the actual matched
symmetric collapse. First use the raw cofinal elementary image
for the ordinary formula; then compare selected HC with all HC in
the raw model; finally use only the saved accessible stage in the
rank cut. The quantified first stage is not added to the defining
formula and no higher-stage absoluteness is presumed. -/
theorem gh_case1_ordinary_theta_iff {R A B S f g : M.Domain} {n : Nat} {p : Fin n → M.Domain}
    (r : GhCase1AlignedRows C h a (R:=R) (A:=A) (B:=B) (S:=S) (f:=f) (g:=g) p)
    (real : Baire_d I w R)
    (φ : HcTwoFormula 0) (ψ : Formula 1 (n+2)) (closed : ψ.FreeClosed)
    (std : Acc M.mem w) {β : M.Domain} (bound : M.mem β m) (wf : Acc M.mem β)
    (first : GhSteelSelectedFirstStage φ (r.symEnv C h a) (a.k.map β)) :
    Formula.satisfies (ghCase1OrdinaryEnv A B R w S p) (hcFirstRead_m φ ψ) ↔
      Formula.satisfies (r.symEnv C h a) (ghSteelSelectedFirstRead_m φ ψ) := by
  let ρ := ghCase1OrdinaryEnv A B R w S p
  let ξ := r.cutEnv C h a
  let σ := r.symEnv C h a
  let raw := image_env_l j ρ
  let selected := image_env_l inc.map ξ
  have wEq := gh_steel_common_cut_omega C h a
  have idxN := Kc_index_d.image_l ZC ZN inc.map inc.inj inc.full a.cutBaire.1 r.idxCut
  have index : Kc_index_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (inc.map r.f₀) (inc.map r.g₀) :=
    wEq ▸ idxN
  have ow : N.mem (inc.map r.o₀) (j w) := wEq ▸ inc.mem.mpr r.zeroCut
  have baireN := gh_steel_cofinal_baire C h real
  have groundRaw : Formula.satisfies ρ (hcFirstRead_m φ ψ) ↔ Formula.satisfies raw (hcFirstRead_m φ ψ) :=
    cr_ground_elementary_l C h _ (hcFirstRead_closed φ ψ closed) ρ raw
      (fun i => gh_steel_cofinal_image C h (ρ.bound i))
  have row : ∀ i : Fin (n+2), raw.bound ⟨i.val+4,by omega⟩ = selected.bound ⟨i.val+7,by omega⟩ :=
    Fin.cases r.rawA.symm (Fin.cases r.rawB.symm (fun i => (r.rawp i).symm))
  have rawSelected := gh_steel_selected_first_read_when_all ZN φ ψ raw selected
    r.rawA r.rawR wEq r.rawS row (funext fun _ => r.rawA.symm) baireN ow index
  obtain ⟨β₀,_,_,_,cutFirst⟩ := gh_case1_aligned_saved_stage C h a r φ std bound wf first
  have dcC := ZFC.dc_l (kp_pair_l (ZF.modelsKP ZC)) a.native a.cutBaire.1
  have cutRaw := gh_steel_selected_first_read_image ZC ZN inc φ ψ ξ a.cutBaire (fun _ q => q)
    r.emptyCut r.zeroCut r.idxCut dcC cutFirst
  have cutSym := gh_steel_matched_first_read_at C h a φ ψ closed ξ σ (r.row C h a std)
    rfl rfl rfl rfl r.emptyCut r.emptySym r.zeroCut r.zeroSym r.idxCut r.idxSym std bound wf first
  exact groundRaw.trans (rawSelected.trans (cutRaw.symm.trans cutSym))

#print axioms gh_case1_aligned_saved_stage
#print axioms gh_case1_ordinary_theta_iff

end UltimateL.Intro.RankMarker
