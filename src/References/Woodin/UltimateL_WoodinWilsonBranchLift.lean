import UltimateL_WoodinWeakCollapseTrees
import UltimateL_CaptureImage

/-! # Lift later branches using only lower-stage tree images

The branch can belong to a later collapse extension, while the
elementary map is defined on the model containing the original tree.
Once the receiving model has the pointwise image of the branch as an
actual sequence, every finite initial segment is the image of an
original finite node. The map need not extend to the model containing
the branch.

This is a local branch step for the comparison used in Wilson's
Corollary 5.4. It does not supply the closed target or the homogeneity
systems of that argument.
-/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open UltimateL.CaptureModel

universe u v g t

variable {M : Structure.{u}} {N : Structure.{v}}
variable {E : Structure.{g}} {D : Structure.{t}}
variable (ZM : M.Models ZF) (ZN : N.Models ZF) (ZE : E.Models ZF) (ZD : D.Models ZF)
variable (e : FullMap M E) (k : FullMap N D)
variable (j : M.Domain → N.Domain) (elementary : Elementary M N j)
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
local_alias "K" => kp_pair_l (ZF.modelsKP ZE)
local_alias "L" => kp_pair_l (ZF.modelsKP ZD)

include elementary in
private theorem transport_fn {n Y s : M.Domain}
    (f : M.IsSetFunctionFromTo I s n Y) : N.IsSetFunctionFromTo J (j s) (j n) (j Y) := by
  let ρ : Env M 3 := ⟨fun i => [n,Y,s].get i,fun _ => n⟩
  let σ : Env N 3 := image_env_l j ρ
  let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
  have hφ : φ.FreeClosed := fn0_m_freeClosed _ _ _ rfl rfl rfl
  exact fn0_function_l (ZF.modelsKP ZN) ((fn0_sat_l ZN.1 σ (.bound 0) (.bound 1) (.bound 2)).mp
    ((elementary φ hφ ρ σ (fun _ => rfl)).mpr
      ((fn0_sat_l ZM.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr
        (fn0_of_function_l (ZF.modelsKP ZM) f))))

include elementary ZN in
theorem later_branch_of_coordinate_rows
    {ω Y F T : M.Domain} (hw : M.IsOmega ω) (hw' : D.IsOmega (k.map (j ω)))
    (finite : Fseq_space_d I ω Y F)
    (target : Fseq_space_d L (k.map (j ω)) (k.map (j Y)) (k.map (j F)))
    {a : E.Domain} {b : D.Domain}
    (fa : E.IsSetFunctionFromTo K a (e.map ω) (e.map Y))
    (fb : D.IsSetFunctionFromTo L b (k.map (j ω)) (k.map (j Y)))
    (branch : Branch_d (e.map F) (e.map T) a)
    (allIndices : ∀ x, D.mem x (k.map (j ω)) → ∃ n, M.mem n ω ∧ k.map (j n) = x)
    (rows : ∀ n y, M.mem n ω → M.mem y Y →
      Entry_d E (e.map n) (e.map y) a → Entry_d D (k.map (j n)) (k.map (j y)) b) :
    Branch_d (k.map (j F)) (k.map (j T)) b := by
  have hwE := image_omega_kp_l e.map e.inj e.full ZM (ZF.modelsKP ZE) hw
  have words := image_fseq_l ZM ZE e.map e.inj e.full hw hwE finite
  have below := (tree_branch_l K ZE hwE words fa).mp branch
  apply (tree_branch_l L ZD hw' target fb).mpr
  intro n hn
  obtain ⟨m,hm,rfl⟩ := allIndices n hn
  obtain ⟨s,st,rs⟩ := below (e.map m) (e.mem.mpr hm)
  obtain ⟨s₀,sT,rfl⟩ := (e.full T s).mp st
  have fs := rs.isSetFunctionFromTo fa
    (hwE.transitive (ZF.modelsKP ZE) (e.map m) (e.mem.mpr hm))
  have fs₀ := ((fe_fn_image_l ZM.1 ZE.1 e.map e.inj e.full m Y s₀).mpr
    (fn0_of_function_l (ZF.modelsKP ZE) fs))
  have movedFn := transport_fn ZM ZN j elementary (fn0_function_l (ZF.modelsKP ZM) fs₀)
  have fk := image_function_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD))
    k.map k.inj k.full movedFn
  refine ⟨k.map (j s₀),k.mem.mpr ((elementary.mem s₀ T).mpr sT),
    (ds_restrict_iff_l L fk fb.1).mpr ?_⟩
  intro p hp
  obtain ⟨i,y,iy⟩ := fk.1.1 p hp
  have fiy : D.PairMember L i y (k.map (j s₀)) := ⟨p,iy,hp⟩
  have im := fk.input_mem_of_pairMember fiy
  obtain ⟨ℓ,hℓ,eq⟩ := allIndices i (hw'.transitive (ZF.modelsKP ZD) _ hn _ im)
  subst i
  have lm := (elementary.mem ℓ m).mp (k.mem.mp im)
  obtain ⟨v,hv,lv⟩ := fs₀.2.1 ℓ lm
  have oldEdge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZM)) ZE.1
  have newEdge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP ZN)) ZD.1
  have ls := (oldEdge _ _ _).mp lv
  have la := ((rs.2 (e.map ℓ) (e.map v)).mp ls).2
  have lb := rows ℓ v (hw.transitive (ZF.modelsKP ZM) m hm ℓ lm) hv la
  have lk := (newEdge _ _ _).mp
    ((Elementary.entry elementary (ZF.modelsKP ZM) (ZF.modelsKP ZN) ℓ v s₀).mpr lv)
  have eq := fk.1.2 (k.map (j ℓ)) (k.map (j v)) y lk fiy
  subst y
  obtain ⟨u,pu,hu⟩ := lb
  exact kpair_unique_l D ZD.1 pu iy ▸ hu

include elementary ZM ZN in
private theorem transport_pair {s x y : M.Domain} (h : KPair_d M s x y) :
    KPair_d N (j s) (j x) (j y) := by
  let ρ : Env M 3 := ⟨fun i => [s,x,y].get i,fun _ => s⟩
  let σ : Env N 3 := image_env_l j ρ
  let φ : Formula 1 3 := kpair0_m (.bound 0) (.bound 1) (.bound 2)
  have hφ : φ.FreeClosed := kpair0_m_freeClosed _ _ _ rfl rfl rfl
  exact (kpair0_sat_l ZN.1 σ (.bound 0) (.bound 1) (.bound 2)).mp
    ((elementary φ hφ ρ σ (fun _ => rfl)).mpr
      ((kpair0_sat_l ZM.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr h))

include elementary ZN in
/-- The resulting branch has the specified real as its first projection.
Only the actual coordinate rows of the source real and branch are
needed from the later extension. -/
theorem later_projection_of_coordinate_rows
    {ω H Y F T : M.Domain} (hw : M.IsOmega ω) (hw' : D.IsOmega (k.map (j ω)))
    (alphabet : M.IsCartesianProduct I Y ω H)
    (finite : Fseq_space_d I ω Y F)
    (target : Fseq_space_d L (k.map (j ω)) (k.map (j Y)) (k.map (j F)))
    {a x : E.Domain} {b y : D.Domain}
    (fa : E.IsSetFunctionFromTo K a (e.map ω) (e.map Y))
    (fb : D.IsSetFunctionFromTo L b (k.map (j ω)) (k.map (j Y)))
    (fy : D.IsSetFunctionFromTo L y (k.map (j ω)) (k.map (j ω)))
    (branch : Branch_d (e.map F) (e.map T) a)
    (left : E.IsLeftFunctionProjection K x a (e.map ω) (e.map ω))
    (allIndices : ∀ x, D.mem x (k.map (j ω)) → ∃ n, M.mem n ω ∧ k.map (j n) = x)
    (rows : ∀ n z, M.mem n ω → M.mem z Y →
      Entry_d E (e.map n) (e.map z) a → Entry_d D (k.map (j n)) (k.map (j z)) b)
    (realRows : ∀ n z, M.mem n ω → M.mem z ω →
      Entry_d E (e.map n) (e.map z) x → Entry_d D (k.map (j n)) (k.map (j z)) y) :
    Tp_projection_d L (k.map (j ω)) (k.map (j ω)) (k.map (j Y)) (k.map (j F)) (k.map (j T)) y := by
  have bt := later_branch_of_coordinate_rows ZM ZN ZE ZD e k j elementary hw hw'
    finite target fa fb branch allIndices rows
  have lift (n z : D.Domain) (nz : Entry_d D n z b) :
      ∃ u v, Entry_d D n u y ∧ KPair_d D z u v := by
    obtain ⟨i,hi,rfl⟩ := allIndices n (fb.input_mem_of_pairMember nz)
    obtain ⟨a',ha',ia⟩ := fa.2.2 (e.map i) (e.mem.mpr hi)
    obtain ⟨m,hm,rfl⟩ := (e.full Y a').mp ha'
    have iz := rows i m hi hm ia
    obtain rfl := fb.1.2 _ _ _ nz iz
    obtain ⟨u,hu,v,_,uv⟩ := (alphabet m).mp hm
    have xp := (left.2 (e.map i) (e.map u)).mpr
      ⟨e.map m,e.map v,ia,image_kpair_l e.map e.full uv⟩
    exact ⟨k.map (j u),k.map (j v),realRows i u hi hu xp,
      image_kpair_l k.map k.full (transport_pair ZM ZN j elementary uv)⟩
  refine ⟨b,fb,bt,fy,fun n r => ?_⟩
  constructor
  · intro nr
    obtain ⟨z,zB,nz⟩ := fb.2.2 n (fy.input_mem_of_pairMember nr)
    obtain ⟨u,v,nu,uv⟩ := lift n z nz
    obtain rfl := fy.1.2 n r u nr nu
    exact ⟨z,v,nz,uv⟩
  · rintro ⟨z,v,nz,zrv⟩
    obtain ⟨u,q,nu,zuq⟩ := lift n z nz
    have eq := (kpair_injective_l D zuq zrv).1
    exact eq ▸ nu

include elementary ZN in
/-- If the lower-stage label map is present as a literal set in the
common ambient, composing it with the source witness constructs the
entire target branch there. This needs neither a global lift of the
elementary embedding nor a postulated target branch. -/
theorem later_projection_of_literal_chart
    (k' : FullMap N E)
    {ω H Y F T : M.Domain} (hw : M.IsOmega ω)
    (alphabet : M.IsCartesianProduct I Y ω H)
    (finite : Fseq_space_d I ω Y F)
    (target : Fseq_space_d K (k'.map (j ω)) (k'.map (j Y)) (k'.map (j F)))
    (sameOmega : e.map ω = k'.map (j ω))
    (fixed : ∀ n, M.mem n ω → e.map n = k'.map (j n))
    {chart x : E.Domain}
    (chartFn : E.IsSetFunctionFromTo K chart (e.map Y) (k'.map (j Y)))
    (reads : ∀ p, M.mem p Y → Entry_d E (e.map p) (k'.map (j p)) chart)
    (projection : Tp_projection_d K (e.map ω) (e.map ω) (e.map Y) (e.map F) (e.map T) x) :
    Tp_projection_d K (k'.map (j ω)) (k'.map (j ω)) (k'.map (j Y)) (k'.map (j F)) (k'.map (j T)) x := by
  obtain ⟨a,fa,branch,left⟩ := projection
  obtain ⟨b,fb,compose⟩ := ZF.fseq_compose_l K ZE chartFn fa
  have fb' : E.IsSetFunctionFromTo K b (k'.map (j ω)) (k'.map (j Y)) := sameOmega ▸ fb
  have fx : E.IsSetFunctionFromTo K x (k'.map (j ω)) (k'.map (j ω)) := sameOmega ▸ left.1
  have hw' : E.IsOmega (k'.map (j ω)) :=
    sameOmega ▸ image_omega_kp_l e.map e.inj e.full ZM (ZF.modelsKP ZE) hw
  have indices d (hd : E.mem d (k'.map (j ω))) :
      ∃ n, M.mem n ω ∧ k'.map (j n) = d := by
    obtain ⟨n,hn,rfl⟩ := (e.full ω d).mp (sameOmega.symm ▸ hd)
    exact ⟨n,hn,(fixed n hn).symm⟩
  have rows n p (hn : M.mem n ω) (hp : M.mem p Y) (np : Entry_d E (e.map n) (e.map p) a) :
      Entry_d E (k'.map (j n)) (k'.map (j p)) b :=
    fixed n hn ▸ ((compose.2 _ _).mpr ⟨e.map p,np,reads p hp⟩)
  exact later_projection_of_coordinate_rows ZM ZN ZE ZE e k' j elementary hw hw'
    alphabet finite target fa fb' fx branch left indices rows
    (fun n z hn hz nz => fixed n hn ▸ fixed z hz ▸ nz)

#print axioms later_branch_of_coordinate_rows
#print axioms later_projection_of_coordinate_rows
#print axioms later_projection_of_literal_chart

end UltimateL.Intro.WeakCollapse
