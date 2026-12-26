import UltimateL_WoodinOrdinaryLevyHomogeneous
import UltimateL_WoodinNormVectorScaleTree

/-! # Literal descent of an OD scale tree through ordinary Lévy forcing

The node set is recovered by one ground Separation formula evaluating
canonical check names. This holds for subsets of an arbitrary old set
defined by a fixed formula with finitely many old parameters. Applied
to the old finite-word space, it yields the entire tree, not just a
trace on old real branches. No bound on its node cardinality is needed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u

section Truth
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {B R z : M.Domain} {G : M.Domain → Prop}
variable (L : Cond_order_d M B R z) (gen : Generic_d M B R z G)
local_alias "E" => extension_l M Z B R z G
variable (j : FullMap M E) (ground : ∀ a, Gval_d M B R z G a (j.map a))
local_alias "ZE" => preserves_zf_l L Z gen

include L gen ground in
/-- Recover an actual old subset under weakly homogeneous forcing.
The formula and its finite *old* parameter row are explicit. This
version asserts ground membership, without any OD hypotheses on the
forcing presentation, parameter row, or bounding set. -/
theorem ground_subset_of_checked_definition (H : Whom_d M B R z)
    {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    {D : M.Domain} {X : E.Domain} (sub : E.MemberSubset X (j.map D))
    (defX : ∀ y, φ.denote (image_env_l j.map ρ) y ↔ E.mem y X) :
    ∃ Y, (∀ a, M.mem a Y ↔ M.mem a D ∧ Gforce_d M B R z φ.code.erase (ρ.push a).bound) ∧
      j.map Y = X := by
  obtain ⟨b,bG⟩ := gen.inhabited
  have ck (a t) (ct : Check_d M b a t) : Qval_d M B R z G t (j.map a) := by
    have named := check_name_l M (check_range_l M Z) (gen.proper b bG).1 ct
    obtain ⟨x,val⟩ := name_value_l (R:=R) (z:=z) (U:=G) named
    exact ((ground a).unique_l L Z gen ⟨b,t,bG,ct,val⟩).symm ▸ val
  let ξ := ((ρ.push B).push R).push z
  let f : Fin (n+1) → Term (n+4) := Fin.cases .newest (fun i => .bound ⟨i.val+4, by omega⟩)
  let ψ : UnarySchema (n+3) := ⟨closedₛ[gforce_closed_l _ _ _ _ _ φ.code.closed rfl rfl rfl
    (Fin.cases rfl (fun _ => rfl))] gforce_m φ.code.erase (.bound 3) (.bound 2) (.bound 1) f⟩
  have read a : ψ.denote ξ a ↔ Gforce_d M B R z φ.code.erase (ρ.push a).bound := by
    have hf : (fun i => (f i).eval (ξ.push a)) = (ρ.push a).bound :=
      funext (Fin.cases rfl (fun _ => rfl))
    apply (UnarySchema.read_open _ _ ξ a).trans
    exact (gforce_sat_l Z.1 φ.code.erase φ.code.closed (ξ.push a) (.bound 3) (.bound 2) (.bound 1) f).trans
      (by change Gforce_d M B R z φ.code.erase _ ↔ _; rw [hf])
  have truth a : Gforce_d M B R z φ.code.erase (ρ.push a).bound ↔ E.mem (j.map a) X :=
    (whom_ground_truth_l L Z gen bG j.map ck H φ.code.erase φ.code.closed (ρ.push a).bound
      ((image_env_l j.map ρ).push (j.map a)) (Fin.cases rfl (fun _ => rfl))).trans
      ((UnarySchema.denote_iff φ _ _).symm.trans (defX (j.map a)))
  obtain ⟨Y,sep⟩ := ZF.separation_exists_d Z ψ ξ D
  have members a := (sep a).trans (and_congr_right fun _ => read a)
  refine ⟨Y,members,ZE.1.eq_of_same_members _ _ fun y => ⟨?_,?_⟩⟩
  · intro yY
    obtain ⟨a,aY,rfl⟩ := (j.full Y y).mp yY
    exact (truth a).mp ((members a).mp aY).2
  · intro yX
    obtain ⟨a,aD,rfl⟩ := (j.full D y).mp (sub y yX)
    exact j.mem.mpr ((members a).mpr ⟨aD,(truth a).mpr yX⟩)

include L gen ground in
/-- OD in the full extension is enough. No new ordinals supplies the
old parameter row for the finite definition. -/
theorem ground_subset_of_ambient_od (H : Whom_d M B R z)
    {D : M.Domain} {X : E.Domain} (sub : E.MemberSubset X (j.map D)) (od : Od_d (M:=E) X) :
    ∃ Y, j.map Y = X := by
  obtain ⟨n,φ,η,ord,defX⟩ := (od_iff_external_l ZE).mp od
  obtain ⟨v,vs⟩ := Classical.axiomOfChoice (fun i =>
    every_ordinal_old Z L gen j ground (ord i))
  let ρ : Env M n := ⟨v,fun _ => D⟩
  have same : ∀ i, (image_env_l j.map ρ).bound i = η.bound i := fun i => (vs i).2
  have read y : (od_member_s φ).denote (image_env_l j.map ρ) y ↔ E.mem y X := by
    refine (UnarySchema.denote_iff _ _ _).trans ?_
    refine (lr_env_congr_l _ (od_member_s φ).code.closed _ (η.push y) (Fin.cases rfl same)).trans ?_
    exact (UnarySchema.denote_iff _ _ _).symm.trans (od_member_sat_l φ η defX y)
  obtain ⟨Y,_,eq⟩ := ground_subset_of_checked_definition Z L gen j ground H (od_member_s φ) ρ sub read
  exact ⟨Y,eq⟩
end Truth

section Trees
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
variable (L : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z L) Z gen
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (j : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (j.map a))

include L gen ground in
/-- Descend a full-collapse OD tree on ω×κ to one exact ground tree.
The possibly newly presented alphabet, finite-word space and node
set are all identified with literal check values. The final projection
is the upper model's projection, quantifying over *all* its branches. -/
theorem ground_positive_tree_of_ambient_od (hw : M.IsOmega w) (odδ : M.IsOrdinal δ)
    {κ Q F T : E.Domain} (ord : E.IsOrdinal κ)
    (p : E.IsCartesianProduct J Q (j.map w) κ) (f : Fseq_space_d J (j.map w) Q F)
    (tree : Tree_d F T) (od : Od_d (M:=E) T) :
    ∃ a A B S : M.Domain, M.IsOrdinal a ∧ M.IsCartesianProduct I A w a ∧
      Fseq_space_d I w A B ∧ Tree_d B S ∧ j.map a = κ ∧ j.map A = Q ∧ j.map B = F ∧ j.map S = T ∧
      ∀ x, Tp_projection_d J (j.map w) (j.map w) (j.map A) (j.map B) (j.map S) x ↔
        Tp_projection_d J (j.map w) (j.map w) Q F T x := by
  obtain ⟨a,oa,eq⟩ := every_ordinal_old Z (Levy.poset Z L) gen j ground ord
  obtain ⟨A,pair⟩ := ZF.exists_cartesianProduct Z I w a
  obtain ⟨B,space⟩ := ZF.fseq_space_exists_l I Z hw A
  have wa := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZE) hw
  have pa := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) j.map j.inj j.full pair
  have ea : j.map A = Q := ZE.1.eq_of_same_members _ _ (fun x => (pa x).trans ((eq.symm ▸ p) x).symm)
  have fs := image_fseq_l Z ZE j.map j.inj j.full hw wa space
  have eb : j.map B = F := ZE.1.eq_of_same_members _ _ (fun x => (fs x).trans ((ea.symm ▸ f) x).symm)
  obtain ⟨S,es⟩ := ground_subset_of_ambient_od Z (Levy.poset Z L) gen j ground
    (L.weaklyHomogeneous Z hw odδ) (eb.symm ▸ tree.1) od
  have upper : Tree_d (j.map B) (j.map S) := by rw [eb,es]; exact tree
  have low : Tree_d B S := by
    refine ⟨(image_subset_iff_l j.map j.inj j.full).mp upper.1,fun x xs y yb sub => ?_⟩
    exact j.mem.mp (upper.2 (j.map x) (j.mem.mpr xs) (j.map y) (j.mem.mpr yb)
      ((image_subset_iff_l j.map j.inj j.full).mpr sub))
  exact ⟨a,A,B,S,oa,pair,space,low,eq,ea,eb,es,fun x => by rw [ea,eb,es]⟩

include L gen ground in
/-- The Steel §8.3 witness predicate has an actual *ground* positive
tree as soon as its full-collapse OD norm graph and the scale limit law
are available. This does not produce such a norm graph or any negative
tree. -/
theorem ground_positive_tree_for_canonical_witness (CE : E.Models ZFC)
    (hw : M.IsOmega w) (odδ : M.IsOrdinal δ)
    {S R A κ H : E.Domain} (oκ : E.IsOrdinal κ)
    (aL : Relative.La_d S A) (φ : HcTwoFormula 1) (defH : Od_d (M:=E) H)
    (dom : ∀ x, (∃ h, Rd_entry_d x h H) ↔ CanonicalScaleSection S (j.map w) R A φ x)
    (typed : ∀ x h, Rd_entry_d x h H → Fn0_d (j.map w) (j.map w) x ∧ Fn0_d (j.map w) κ h)
    (lim : ∀ x h a V : E.Domain, Fn0_d (j.map w) (j.map w) x → Fn0_d (j.map w) κ h →
      Fn0_d (j.map w) V a →
      (∀ i y, Rd_entry_d i y a → CanonicalScaleSection S (j.map w) R A φ y) →
      (∀ n, E.mem n (j.map w) → ∀ y, Rd_entry_d n y a →
        ∃ g, Rd_entry_d y g H ∧ ∀ i, E.mem i n → ∀ p q,
          Rd_entry_d i p x → Rd_entry_d i q h → Rd_entry_d i p y ∧ Rd_entry_d i q g) →
      CanonicalScaleSection S (j.map w) R A φ x) :
    ∃ α Q F T : M.Domain, M.IsOrdinal α ∧ j.map α = κ ∧ M.IsCartesianProduct I Q w α ∧
      Fseq_space_d I w Q F ∧ Tree_d F T ∧
      ∀ x, Tp_projection_d J (j.map w) (j.map w) (j.map Q) (j.map F) (j.map T) x ↔
        CanonicalScaleSection S (j.map w) R A φ x := by
  have wa := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZE) hw
  obtain ⟨Q,F,T,prod,words,tree,od,proj⟩ := od_scale_tree_for_canonical_witness CE wa oκ aL φ defH dom typed lim
  obtain ⟨α,Q₀,F₀,T₀,oa,p₀,f₀,t₀,ea,_,_,_,same⟩ :=
    ground_positive_tree_of_ambient_od Z L gen j ground hw odδ oκ prod words tree od
  exact ⟨α,Q₀,F₀,T₀,oa,ea,p₀,f₀,t₀,fun x => (same x).trans (proj x)⟩

end Trees
#print axioms ground_subset_of_checked_definition
#print axioms ground_subset_of_ambient_od
#print axioms ground_positive_tree_of_ambient_od
#print axioms ground_positive_tree_for_canonical_witness
end UltimateL.Intro.WeakCollapse
