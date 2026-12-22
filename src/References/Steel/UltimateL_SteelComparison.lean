import UltimateL_SteelSystems
import UltimateL_LevyCollapse

/-! Transfer of entire descent witnesses for the native countable tower.
The index set is the ground model's ω, not Lean's Nat. Neither an
external well-foundedness assumption nor a global choice of names is used. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (a : CountablePresentation CM order g)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J
local_alias "O" => ct_order_l Z carrier order
local_alias "CD" => preserves_zfc_l O CM g
local_alias "ZD" => preserves_zf_l O Z g
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order g)
local_alias "ι" => {n : M.Domain // M.mem n w}
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map
local_alias "re" => (fun n : ι => e n.val)
local_alias "rj" => (fun n : ι => j n.val)

theorem checked_cover : Covers (M := D) (e w) re := by
  intro x hx
  obtain ⟨n,hn,rfl⟩ := (a.e.full w x).mp hx
  exact ⟨⟨n,hn⟩,rfl⟩

include hw wd rank carrier

theorem copy_omega : i (j w) = e w ∧ ∀ n : ι, i (j n.val) = e n.val := by
  obtain ⟨π,_,_,copies,t,it,_,eq,fix,_⟩ := ct_reals_l CM hw wd rank carrier order g
    e a.e.inj a.e.full a.ground
  have same : i = π := funext fun p =>
    Ct_copy_d.unique_l CM order g e ZD (a.copy p) (copies p)
  have pts p (hp : J p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((carrier p).mp (g.proper p hp).1).1
    exact stat.2.2.1
  rw [same,(ft_image_eq_l Z order g pts (a.image w) it).mpr rfl]
  exact ⟨eq,fun n => fix n.val (j n.val) n.property (a.image _)⟩

theorem lift_list {S : M.Domain} {h : ι → M.Domain}
    (code : Coded (M := D) (e w) re (fun n => e (h n))) (bound : ∀ n, M.mem (h n) S) :
    Coded (M := N) (j w) rj (fun n => j (h n)) := by
  obtain ⟨F,fn,read⟩ := retarget_code (checked_cover CM order g a) code
    (fun n => a.e.mem.mpr (bound n))
  obtain ⟨H,law⟩ := ct_named_function_l CM hw wd rank carrier order g e
    a.e.inj a.e.full a.ground fn
  obtain ⟨fh,rows⟩ := law _ _ (a.image w) (a.image S)
  exact ⟨_,H,fh,fun n => (rows _ _ _ _ n.property (bound n) (a.image _) (a.image _)).mpr (read n)⟩

variable {X : M.Domain} {ν : ι → D.Domain} {μ : ι → M.Domain}
    {next : ι → ι → Prop} {p : ι → ι → M.Domain}
    (ultra : ∀ n, FilterZF.Maximal_d (ℳ := D) (e X) (ν n))
    (tr : ∀ n, OldTrace a.e X (μ n) (ν n))
    (projfn : ∀ n m, next n m → Fn0_d (M := M) X X (p n m))

include ultra tr projfn
/-- Transfer from the extension using one internally chosen graph of
approximants. Its entries are old but the graph need not be old. -/
theorem descent_up (measures : Coded (M := D) (e w) re ν)
    (closed : ∀ n, CompleteOn (M := D) (e P) (ν n))
    (coherent : ∀ n m, next n m → Projects (M := D) (ν n) (ν m) (e (p n m)))
    (d : Descent (M := D) (e w) (e X) re ν next (fun n m => e (p n m))) :
    Descent (M := N) (j w) (j X) rj (fun n => j (μ n)) next (fun n m => j (p n m)) := by
  obtain ⟨B,f,ob,code,ff,drops⟩ := d
  obtain ⟨Y,oy,rfl⟩ := every_ordinal_old Z O g a.e a.ground ob
  obtain ⟨S,pool⟩ := ZF.exists_functionSpace Z I X Y
  obtain ⟨h,ch,read⟩ := choose_agreement CD (checked_cover CM order g a) measures code
    (S := e S) (by
      intro n
      obtain ⟨b,A,fb,ax,large,law⟩ := old_function Z O g a.e a.ground (ultra n) (closed n) (ff n)
      exact ⟨e b,a.e.mem.mpr ((pool b).mpr (fn0_function_l (ZF.modelsKP Z) fb)),
        agree_old a.e fb ax large law⟩)
  have old n := (a.e.full S _).mp (read n).1
  let b n := Classical.choose (old n)
  have bound n : M.mem (b n) S := (Classical.choose_spec (old n)).1
  have eq : (fun n => e (b n)) = h := funext fun n => (Classical.choose_spec (old n)).2
  have fb n := fn0_of_function_l (ZF.modelsKP Z) ((pool _).mp (bound n))
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  let ρ : Env M 1 := ⟨fun _ => Y,fun _ => Y⟩
  have oj : N.IsOrdinal (j Y) := (Formula.satisfies_isOrdinal_iff (image_env_l j ρ) .newest).mp
    ((el _ (by simp -implicitDefEqProofs) ρ).mp ((Formula.satisfies_isOrdinal_iff ρ .newest).mpr oy))
  have ch' : Coded (M := D) (e w) re (fun n => e (b n)) := eq.symm ▸ ch
  refine ⟨j Y,fun n => j (b n),oj,lift_list CM order g hw wd rank carrier a ch' bound,
    fun n => lift_fn Z ZN j el (fb n),fun n m nm => ?_⟩
  have agree k : Agree (M := D) (ν k) (f k) (e (b k)) :=
    (congrFun eq k).symm ▸ (read k).2
  have fp := projfn n m nm
  have efp := (fe_fn_image_l Z.1 ZD.1 e a.e.inj a.e.full _ _ _).mp fp
  exact lift_drop Z ZN j el (trace_drop Z a.e (tr m) (ultra m) fp (fb n) (fb m)
    (replace_drop (ultra m) (coherent n m nm) efp (ff n) (ff m)
      (agree n) (agree m) (drops n m nm)))

/-- Pull the entire sequence back by the restriction of the constant
embedding. A ground core of each comparison set suffices. -/
theorem descent_down (small : ∀ n q, J q → CompleteOn (M := D) (e q) (ν n))
    (d : Descent (M := N) (j w) (j X) rj (fun n => j (μ n)) next (fun n m => j (p n m))) :
    Descent (M := D) (e w) (e X) re ν next (fun n m => e (p n m)) := by
  obtain ⟨Y,f,oy,code,ff,drops⟩ := d
  obtain ⟨eq,fix⟩ := copy_omega CM order g hw wd rank carrier a
  have ef := code.map ZN ZD a.i
  change Coded (M := D) (i (j w)) (fun n : ι => i (j n.val)) (fun n => i (f n)) at ef
  rw [eq,show (fun n : ι => i (j n.val)) = re from funext fix] at ef
  obtain ⟨H,fh,rows⟩ := restriction CM order g a hw wd rank carrier X
  have iff' n := (fe_fn_image_l ZN.1 ZD.1 i a.i.inj a.i.full _ _ _).mp (ff n)
  obtain ⟨h,ch,comp⟩ := compose_rows CD (checked_cover CM order g a) ef fh iff'
  have oi := (image_ordinal_kp_iff_l i a.i.inj a.i.full (ZF.modelsKP ZN) (ZF.modelsKP ZD)).mp oy
  refine ⟨_,h,oi,ch,fun n => (comp n).1,fun n m nm => ?_⟩
  obtain ⟨A,ha,onA⟩ := drops n m nm
  have closed q (gq : J q) := OldTrace.complete Z a.e ZD (tr m) (ultra m) (small m q gq)
  obtain ⟨B,hb,ba⟩ := ground_core CM order g a closed ha
  obtain ⟨bx,large⟩ := (tr m B).mp hb
  refine ⟨_,large,fun t ht => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (a.e.full _ _).mp ht
  have pts q (hq : J q) : ∃ y, M.mem y q := by
    obtain ⟨_,_,_,_,stat⟩ := ((carrier q).mp (g.proper q hq).1).1
    exact stat.2.2.1
  have jx := (ft_image_member_l Z order g pts (a.image x) (a.image B)).mpr hx
  obtain ⟨y,u,v,xy,yu,xv,vu⟩ := onA _ (ba _ jx)
  have fp := projfn n m nm
  obtain ⟨z,hz,xz⟩ := fp.2.1 x (bx x hx)
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  have ey := unique_edge (lift_fn Z ZN j el fp) xy (lift_edge Z ZN j el xz)
  subst y
  exact ⟨_,_,_,mapped_edge a.e xz,
    ((comp n).value_l fh (iff' n) (rows z hz)).mpr (mapped_edge a.i yu),
    ((comp m).value_l fh (iff' m) (rows x (bx x hx))).mpr (mapped_edge a.i xv),a.i.mem.mpr vu⟩

end UltimateL.Sealing.Measure
