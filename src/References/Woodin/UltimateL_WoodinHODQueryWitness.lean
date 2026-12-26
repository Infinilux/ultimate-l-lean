import UltimateL_WoodinHODProjection
import YesMetaZFC.SetTheory.InnerModel.HOD.BracketChoice
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage
import YesMetaZFC.SetTheory.Pmax.Parameter.HCElementarity

/-! Real parameters already in HOD may be used in a query-tree
presentation.  When the parameter is arbitrary, the witness belongs
to HOD[a], and cannot be claimed to belong to HOD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z

theorem od_of_ob_hod_parameter {a T : M.Domain}
    (ha : Hod_d (M := M) a) (ht : Ob_d (M := M) a T) : Od_d (M := M) T := by
  obtain ⟨w, hw⟩ := ZF.exists_omega Z
  exact (ob_ordinal_parameter_l Z (hw.isOrdinal (ZF.modelsKP Z))).mp
    (ob_trans_l Z (ob_of_od_l Z w (hod_od_l ha)) ht)

/-- The actual smaller HOD in §9.3 already contains x. A tree for a
query depending on x and ordinal parameters thus needs only OD(x),
not a parameter-free presentation. -/
theorem hod_witness_of_ob_tree {a w κ Q G T : M.Domain}
    (ha : Hod_d (M := M) a) (hw : M.IsOmega w) (ok : M.IsOrdinal κ)
    (prod : M.IsCartesianProduct J Q w κ)
    (gs : Fseq_space_d J w Q G) (tree : Tree_d (M := M) G T)
    (od : Ob_d (M := M) a T)
    (has : ∃ x, Tp_projection_d J w w Q G T x) :
    ∃ x, Hod_d (M := M) x ∧ Tp_projection_d J w w Q G T x :=
  hod_witness_of_od_tree Z hw ok prod gs tree (od_of_ob_hod_parameter Z ha od) has

/-- If the real was not known to be OD, use the actual ZFC model
HOD[a]. Its ordinal tree can still be recovered and it has its own DC.
The real is included as a parameter (its graph consists of ordinal
pairs), not through an unproved fullness on arbitrary sets. -/
theorem hb_real_parameter {w a : M.Domain} (hw : M.IsOmega w)
    (h : Fn0_d (M := M) w w a) : Hb_d (M := M) a a := by
  refine ha_of_members_l Z (oa_bracket_l.mpr (ob_parameter_l Z a)) ?_
  intro p hp
  obtain ⟨i,hi,j,hj,pair⟩ := h.1 p hp
  have o := hw.isOrdinal (ZF.modelsKP Z)
  exact hb_of_hod_l Z a (hod_kpair Z (hod_ordinal_l Z (o.mem hi)) (hod_ordinal_l Z (o.mem hj)) pair)

theorem hb_witness_of_ob_tree {a w κ Q G T : M.Domain}
    (hw : M.IsOmega w) (ok : M.IsOrdinal κ)
    (prod : M.IsCartesianProduct J Q w κ)
    (gs : Fseq_space_d J w Q G) (tree : Tree_d (M := M) G T)
    (od : Ob_d (M := M) a T)
    (has : ∃ x, Tp_projection_d J w w Q G T x) :
    ∃ x, Hb_d (M := M) a x ∧ Tp_projection_d J w w Q G T x := by
  let H := hb_model_l Z a
  let C := hb_model_zfc_l Z a
  let W := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
      ⟨fun h => ⟨⟨y,ha_trans_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨u,hu⟩ := ZF.exists_omega W
  have uo := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hu
  obtain rfl : e.map u = w := uo.eq_l Z.1 hw
  let l : H.Domain := ⟨κ,ha_ordinal_l Z false a ok⟩
  obtain ⟨q,qp⟩ := ZF.exists_cartesianProduct W I u l
  have qp' : M.IsCartesianProduct J (e.map q) (e.map u) κ :=
    image_product_l e.map e.inj e.full qp
  obtain rfl : e.map q = Q := Z.1.eq_of_same_members _ _
    (fun t => (qp' t).trans (prod t).symm)
  obtain ⟨f,fs⟩ := ZF.fseq_space_exists_l I W hu q
  have fs' := image_fseq_l W Z e.map e.inj e.full hu uo fs
  obtain rfl : e.map f = G := Z.1.eq_of_same_members _ _
    (fun t => (fs' t).trans (gs t).symm)
  have ht : Hb_d (M := M) a T := ha_of_members_l Z (oa_bracket_l.mpr od)
    (fun p hp => ha_trans_l f.property (tree.1 p hp))
  let t : H.Domain := ⟨T,ht⟩
  let ρ : Env H 3 := ⟨fun i => [u,q,t].get i, fun _ => t⟩
  have ti : Tree_d (M := H) f t := by
    exact (mh_tree_iff_l W hu fs).mp
      ((mh_tree_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
        ((delta0_image_l e.map e.inj e.full (mh_tree_delta_l ..) ρ).mpr
          ((mh_tree_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
            ((mh_tree_iff_l Z hw gs).mpr tree))))
  obtain ⟨_,p,fp,br,_⟩ := has
  have ex : ∃ y : H.Domain, H.IsSetFunctionFromTo I y u q ∧ Branch_d (M := H) f t y := by
    apply Classical.byContradiction
    intro no
    obtain ⟨b,R,rk⟩ := tree_rank_l W hu (ZFC.dc_l I C hu) fs ti
      (fun y fy bys => no ⟨y,fy,bys⟩)
    let η : Env H 5 := ⟨fun i => [u,q,t,b,R].get i,fun _ => u⟩
    have up : Cg_rank_d (M := M) (e.map u) (e.map q) T (e.map b) (e.map R) :=
      (cg_rank0_sat_l (ZF.modelsKP Z) (image_env_l e.map η) (.bound 0) (.bound 1) (.bound 2)
        (.bound 3) (.bound 4)).mp
      ((delta0_image_l e.map e.inj e.full (cg_rank0_delta_l ..) η).mp
        ((cg_rank0_sat_l (ZF.modelsKP W) η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr rk))
    exact Cg_rank_d.no_branch_l Z hw gs tree up fp br
  obtain ⟨y,fy,hbr⟩ := ex
  obtain ⟨d,left⟩ := tp_left_l I W qp
  obtain ⟨z,_,recode⟩ := ZF.fseq_compose_l I W left.1 fy
  have small : Tp_projection_d I u u q f t z := ⟨y,fy,hbr,(left.projection_l I W fy).mp recode⟩
  exact ⟨z.val,z.property,(projection_trace_of_inner_tree W Z e hu (ZFC.dc_l I C hu)
    fs gs ti).mp small⟩

#print axioms od_of_ob_hod_parameter
#print axioms hod_witness_of_ob_tree
#print axioms hb_real_parameter
#print axioms hb_witness_of_ob_tree

section Code
variable {N : Structure.{u}} (e : FullMap N M)
include e
omit Z in
/-- Validity of an actual real code for a hereditarily countable set
descends through a full map. The well-foundedness check quantifies
over real descending sequences, so only the downward implication holds
by this argument. No external well-foundedness is used. -/
theorem hc_code_valid_down {F G b r : N.Domain} {A R : M.Domain}
    (reals : ∀ c, N.mem c r → M.mem (e.map c) R)
    (h : Rt_truth_d A R kc_valid_t (fun i => [e.map F,e.map G,e.map b].get i)) :
    Rt_truth_d r r kc_valid_t (fun i => [F,G,b].get i) := by
  let ρ : Env N 3 := ⟨fun i => [F,G,b].get i,fun _ => r⟩
  let η : Env M 3 := ⟨fun i => [e.map F,e.map G,e.map b].get i,fun _ => A⟩
  let η' (c : M.Domain) : Env M 4 := ⟨Fin.cases c η.bound, fun _ => A⟩
  let ρ' (c : N.Domain) : Env N 4 := ⟨Fin.cases c ρ.bound, fun _ => r⟩
  simp only [kc_valid_t, Rt_truth_d] at h ⊢
  have h1 : Formula.satisfies η (kc_shape_m (.bound 0) (.bound 1) (.bound 2)) := h.1
  have no (c : M.Domain) (hc : M.mem c R) :
      ¬ Formula.satisfies (η' c) (kc_desc_m (.bound 1) (.bound 2) (.bound 3) .newest) :=
    fun d => h.2 ⟨c,hc,d⟩
  have eq : (image_env_l e.map ρ).bound = η.bound :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have sh : Formula.satisfies ρ (kc_shape_m (.bound 0) (.bound 1) (.bound 2)) :=
    (delta0_image_l e.map e.inj e.full (kc_shape_delta_l ..) ρ).mpr
      ((Formula.closed_env_l _ (kc_shape_closed_l _ _ _ rfl rfl rfl) eq).mpr h1)
  refine ⟨sh,?_⟩
  rintro ⟨c,cr,hc⟩
  have eq' : (image_env_l e.map (ρ' c)).bound = (η' (e.map c)).bound :=
    funext (Fin.cases rfl (fun i => congrFun eq i))
  exact no (e.map c) (reals c cr)
    ((Formula.closed_env_l _ (kc_desc_closed_l _ _ _ _ rfl rfl rfl rfl) eq').mp
      ((delta0_image_l e.map e.inj e.full (kc_desc_delta_l ..) (ρ' c)).mp hc))
end Code

/-- The exact real witness section for an existential HC query. Its
parameters include the two columns of the HC coding convention and
real names for the old HC variables. No formula truth in HOD is
assumed in the definition. -/
noncomputable def HCQuerySection {M : Structure.{u}} {n m : Nat}
    (A R : M.Domain) (φ : Kh_form_m (n+1)) (p q : Fin m) (τ : Fin n → Fin m)
    (v : Fin m → M.Domain) (b : M.Domain) : Prop :=
  M.mem b R ∧ Rt_truth_d A R
    (.conj (kc_rt_rename_m kc_valid_t (fun k => [p.succ,q.succ,0].get k))
      (kc_hc_compile_m φ p.succ q.succ (Fin.cases 0 (fun i => (τ i).succ)))) (Fin.cases b v)

/-- A real coding a witness from an OD(x) tree on the exact compiled
section gives an actual HC witness in HOD. The comparison is to the
outer query with its original predicate A, not a changed predicate.
The only descriptive-set-theoretic input is the supplied projection
equation for this precise section. -/
theorem hod_hc_exists_of_ob_query_tree
    {a A R κ P G T : M.Domain}
    (aH : Hod_d (M := M) a)
    (w : (hod_model_l Z).Domain)
    (hw : (hod_model_l Z).IsOmega w)
    (dc : Dc_d J w.val) (ok : M.IsOrdinal κ)
    (reals : ∀ r, M.mem r R ↔ Fn0_d w.val w.val r)
    (sub : M.MemberSubset A R)
    (prod : M.IsCartesianProduct J P w.val κ)
    (gs : Fseq_space_d J w.val P G)
    (tree : Tree_d (M := M) G T) (od : Ob_d (M := M) a T)
    {n m : Nat} (φ : Kh_form_m (n+1)) (p q : Fin m) (τ : Fin n → Fin m)
    (v : Fin m → (hod_model_l Z).Domain) (s : Fin n → (hod_model_l Z).Domain)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (hod_zfc Z)))) w (v p) (v q))
    (z : (hod_model_l Z).Domain)
    (hz : ∀ t, ¬ (hod_model_l Z).mem t z) (zw : (hod_model_l Z).mem z w)
    (hn : ∀ i, Kh_name_d w z (v p) (v q) (v (τ i)) (s i))
    (eq : ∀ b, Tp_projection_d J w.val w.val P G T b ↔
      HCQuerySection A R φ p q τ (fun i => (v i).val) b)
    (ex : Kh_truth_d A (Kh_counted_d w.val) (.existsE φ) (fun i => (s i).val)) :
    ∃ x : (hod_model_l Z).Domain, Kh_counted_d w x ∧
      Kh_truth_d A (Kh_counted_d w.val) φ (Fin.cases x.val (fun i => (s i).val)) := by
  let H := hod_model_l Z
  let C := hod_zfc Z
  let W := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  have ow := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw
  have zi : ∀ t, ¬ M.mem t z.val := fun t h => ((e.full z t).mp h).elim (fun u hu => hz u hu.1)
  have index := idx.image_l W Z e.map e.inj e.full hw
  let v' (i : Fin m) := (v i).val
  let s' (i : Fin n) := (s i).val
  have nameImage {b x : H.Domain} (h : Kh_name_d w z (v p) (v q) b x) :
      Kh_name_d w.val z.val (v' p) (v' q) b.val x.val := by
    obtain ⟨D,Y,F,cert⟩ := h
    exact ⟨D.val,Y.val,F.val,cert.image_l W Z e.map e.inj e.full⟩
  have w' : M.mem z.val w.val := zw
  have full : ∃ b, HCQuerySection A R φ p q τ v' b :=
    (kc_hc_compile_truth_l Z ow dc zi w' reals sub (.existsE φ) p q τ v' s'
      index (fun i => nameImage (hn i))).mpr ex
  obtain ⟨b,bH,bp⟩ := hod_witness_of_ob_tree Z aH ow ok prod gs tree od
    (full.imp (fun b h => (eq b).mpr h))
  obtain ⟨bR,guard,truth⟩ := (eq b).mp bp
  let b₀ : H.Domain := ⟨b,bH⟩
  obtain ⟨r,br⟩ := baire_exists_l I W hw
  have read c : H.mem c r ↔ Fn0_d w w c :=
    (br.2 c).trans ⟨fn0_of_function_l (ZF.modelsKP W),fn0_function_l (ZF.modelsKP W)⟩
  have rf (c : H.Domain) : Fn0_d w w c ↔ Fn0_d w.val w.val c.val := by
    let η : Env H 2 := ⟨fun i => [w,c].get i, fun _ => w⟩
    exact (fn0_sat_l W.1 η (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l e.map e.inj e.full (fn0_delta_l ..) η).trans
       (fn0_sat_l Z.1 (image_env_l e.map η) (.bound 0) (.bound 0) (.bound 1)))
  have valid : Rt_truth_d A R kc_valid_t (fun i => [v' p,v' q,b].get i) :=
    (kc_guard_truth_l v' p q b).mp guard
  have loc := hc_code_valid_down e (b := b₀) (r := r)
    (fun c hc => (reals _).mpr ((rf c).mp ((read c).mp hc))) valid
  obtain ⟨x,xhc,xname⟩ := kc_valid_name_l W hw (ZFC.dc_l I C hw) hz zw read idx
    ((read b₀).mpr ((rf b₀).mpr ((reals b).mp bR))) loc
  let τ' : Fin (n+1) → Fin (m+1) := Fin.cases 0 (fun i => (τ i).succ)
  refine ⟨x,xhc,?_⟩
  let Vb : Fin (m+1) → M.Domain := Fin.cases b v'
  let Sx : Fin (n+1) → M.Domain := Fin.cases x.val s'
  exact (kc_hc_compile_truth_l Z ow dc zi w' reals sub φ p.succ q.succ τ'
    Vb Sx (show Kc_index_d J w.val (Vb p.succ) (Vb q.succ) from index)
    (Fin.cases (nameImage xname) (fun i => nameImage (hn i)))).mp truth

#print axioms hc_code_valid_down
#print axioms hod_hc_exists_of_ob_query_tree


/-- Actual `HC^HOD` seen as a subclass of the outer model:
a member must come with an internal HOD countable transitive cover. -/
def HodHC (w : (hod_model_l Z).Domain) (x : M.Domain) : Prop :=
  ∃ b : (hod_model_l Z).Domain, b.val = x ∧ Kh_counted_d w b

/-- Tarski--Vaught for the actual predicate trace. Every existential
query uses its own OD(a) tree, on the precise real section with
only real parameters
`HCQuerySection`; no elementary comparison is supplied as a premise.
The theorem does not produce those trees from UB or from AD. -/
theorem hod_hc_trace_of_ob_query_trees
    {a A A₀ R : M.Domain} (aH : Hod_d (M := M) a)
    (w : (hod_model_l Z).Domain)
    (hw : (hod_model_l Z).IsOmega w) (dc : Dc_d J w.val)
    (reals : ∀ r, M.mem r R ↔ Fn0_d w.val w.val r)
    (sub : M.MemberSubset A R)
    (trace : ∀ b, HodHC Z w b → (M.mem b A₀ ↔ M.mem b A))
    (trees : ∀ {n m : Nat} (φ : Kh_form_m (n+1)) (p q : Fin m) (τ : Fin n → Fin m)
      (v : Fin m → (hod_model_l Z).Domain),
      (∀ i, Fn0_d w w (v i)) →
      ∃ κ P G T : M.Domain, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w.val κ ∧
        Fseq_space_d J w.val P G ∧ Tree_d (M := M) G T ∧ Ob_d (M := M) a T ∧
        ∀ b, Tp_projection_d J w.val w.val P G T b ↔
          HCQuerySection A R φ p q τ (fun i => (v i).val) b)
    {n : Nat} (φ : Kh_form_m n) (v : Fin n → M.Domain) (hv : ∀ i, HodHC Z w (v i)) :
    Kh_truth_d A₀ (HodHC Z w) φ v ↔ Kh_truth_d A (Kh_counted_d w.val) φ v := by
  classical
  let H := hod_model_l Z
  let W := ZFC.models_zf_l (hod_zfc Z)
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  have incl (b : M.Domain) (hb : HodHC Z w b) : Kh_counted_d w.val b := by
    obtain ⟨y,rfl,U,h,c⟩ := hb
    let ρ : Env H 4 := ⟨fun i => [w,U,h,y].get i,fun _ => w⟩
    refine ⟨U.val,h.val,?_⟩
    exact (kc_cover_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e.map e.inj e.full (kc_cover_delta_l ..) ρ).mp
        ((kc_cover_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr c))
  apply kh_truth_restrict_l incl trace _ φ v hv
  intro k ψ xs hs hit
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l W hw
  obtain ⟨ys,hys⟩ := Classical.axiomOfChoice hs
  have hn (i : Fin k) : ∃ b : H.Domain, Fn0_d w w b ∧ Kh_name_d w z f g b (ys i) := by
    obtain ⟨U,h,c⟩ := (hys i).2
    obtain ⟨b,D,F,br,cert⟩ := kc_object_encode_l W hw zw idx c
    exact ⟨b,br.1,D,U,F,cert⟩
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice hn
  let args : Fin (k+2) → H.Domain := Fin.cases f (Fin.cases g b)
  let τ (i : Fin k) : Fin (k+2) := i.succ.succ
  obtain ⟨κ,P,G,T,ok,prod,space,tree,od,eq⟩ := trees ψ 0 1 τ args
    (Fin.cases idx.fst (Fin.cases idx.snd (fun i => (hb i).1)))
  have ey : (fun i => (ys i).val) = xs := funext (fun i => (hys i).1)
  have hit' : Kh_truth_d A (Kh_counted_d w.val) (.existsE ψ) (fun i => (ys i).val) := ey.symm ▸ hit
  obtain ⟨x,hx,pass⟩ := hod_hc_exists_of_ob_query_tree Z aH w hw dc ok reals sub prod space tree od
    ψ 0 1 τ args ys idx z hz zw (fun i => (hb i).2) eq hit'
  exact ⟨x.val,⟨x,rfl,hx⟩,ey ▸ pass⟩

#print axioms hod_hc_trace_of_ob_query_trees

end UltimateL.Intro.RankMarker
