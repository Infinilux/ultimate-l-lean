import UltimateL_WoodinIssue30LocalTree

/-!
# Issue 30: a bounded forcing name for a formula of unbounded parameters

Only the collapse and ω must fit inside the transitive rank source.
Construct the full pool of nice names for subsets of ω × ω *inside*
the source. The ground uses its own forcing relation to separate a
weighted subfamily. The resulting name belongs to the source even
when none of the defining parameters do. For every generic containing
the check base its interpretation is correct on every real, including
new ones. No hull correctness or tree premise occurs here.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section
variable (z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP z)

/-- An explicit graph condition, not a universal hypothesis about
generic extensions. The formula's parameters are ground names.
The check base b will be the empty sequence for a collapse. -/
def Issue30Term {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    (w P V b D σ : M.Domain) : Prop :=
  M.IsCartesianProduct J D w w ∧ M.mem b P ∧ Name_d M P σ ∧
  ∀ s p, Entry_d M s p σ ↔ Ck_bound_d P b D s ∧ M.mem p P ∧
    Forces_d M P V P φ.code.erase (ρ.push s) p

set_option maxHeartbeats 1600000 in
/-- Build the name in the source rank without reflecting forcing
truth or the parameters of φ into that rank. -/
theorem issue30_bounded_term {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    {w P V b θ X c R : M.Domain}
    (rank : V_d J θ X) (lim : M.IsLimitOrdinal θ)
    (source : Smem_d J c X R)
    (native : (smdl_structure_l J (R:=R) source.1.2.1).Models ZF)
    (wx : M.mem w X) (px : M.mem P X) (bp : M.mem b P) :
    ∃ D σ, M.mem D X ∧ M.mem σ X ∧ Issue30Term z φ ρ w P V b D σ := by
  let L := smdl_structure_l J (R:=R) source.1.2.1
  let w₀ : L.Domain := ⟨w,wx⟩
  let P₀ : L.Domain := ⟨P,px⟩
  have tr := v_transitive_l J rank
  let b₀ : L.Domain := ⟨b,tr P px b bp⟩
  have inj : Function.Injective (Subtype.val : L.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have full := smem_full_l J source tr
  have bp₀ : L.mem b₀ P₀ := (image_member_l (M:=L) (N:=M) Subtype.val inj full).mp bp
  obtainₛ D, sq := ⟪w₀ × w₀⟫ using (kp_pair_l (ZF.modelsKP native))
  have prod := image_product_l (hEN:=z.1) (hPN:=KP.exists_pair (ZF.modelsKP z)) Subtype.val inj full sq
  obtain ⟨W,pool₀⟩ := ck_pool_exists_l native bp₀ D
  have pool := Smem_d.check_pool_l z source tr rank native pool₀
  let δ := ((ρ.push P).push V).push P
  let es : Fin n → Term (n+5) := fun i => .bound ⟨i.val+5,by omega⟩
  have hδ a b : (⟨fun i => (es i).eval ((δ.push a).push b), ((δ.push a).push b).free⟩ :
      Env M n) = ρ := by cases ρ; rfl
  let ψ : BinarySchema (n+3) := {
    code := closedₛ[force_at_closed_l _ _ _ _ _ _ φ.code.closed
      (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl]
      force_at_m φ.code.erase (Fin.cases (.bound 1) es) (.bound 4) (.bound 3) (.bound 2) .newest }
  have read s p : ψ.denote δ s p ↔ Forces_d M P V P φ.code.erase (ρ.push s) p := by
    simp only [schema_eval,ψ,force_at_sat_l,args_cons_l,hδ]
    rfl
  obtain ⟨σ,ns,parts,rows⟩ := name_comp_l M z ψ δ P W.val (fun _ h => pool.name_l z bp h)
  obtain ⟨Y,hy,wy,py⟩ := v_joint_bound_l J rank W.property px
  refine ⟨D.val,σ,D.property,v_relation_mem_l J rank lim hy ?_,prod,bp,ns,?_⟩
  · intro t ht
    obtain ⟨s,p,sw,hp,pair,_⟩ := (parts t).mp ht
    exact ⟨s,wy s sw,p,py p hp,pair⟩
  · intro s p
    exact (rows s p).trans (and_congr (pool s) (and_congr Iff.rfl (read s p)))

set_option maxHeartbeats 1200000 in
/-- One ground name, all generics through b, all reals in each
extension. In particular no name for the queried real is supplied. -/
theorem issue30_bounded_term_truth {n : Nat} {φ : UnarySchema n} {ρ : Env M n}
    {w P V b D σ : M.Domain} (code : Issue30Term z φ ρ w P V b D σ)
    (O : Cond_order_d M P V P) {G : M.Domain → Prop}
    (gen : Generic_d M P V P G) (gb : G b)
    {η : Env (extension_l M z P V P G) n} (vals : Env_val_d z ρ η)
    {y r v : (extension_l M z P V P G).Domain}
    (wval : Gval_d M P V P G w r) (vσ : Qval_d M P V P G σ v)
    (real : Fn0_d r r y) :
    (extension_l M z P V P G).mem y v ↔ φ.denote η y := by
  let E := extension_l M z P V P G
  have ZE := preserves_zf_l O z gen
  obtain ⟨j,jc,jf,ji⟩ := check_map_l O z gen gb
  have eq : j w = r := (gval_check_map_l O z gen gb j jc w r).mp wval
  subst r
  obtain ⟨W,pool⟩ := ck_pool_exists_l z code.2.1 D
  have sq := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) j ji jf code.1
  have sub : E.MemberSubset y (j D) := by
    intro t ht
    obtain ⟨a,ha,d,hd,pair⟩ := real.1 t ht
    exact (sq t).mpr ⟨a,ha,d,hd,pair⟩
  constructor
  · intro mem
    obtain ⟨s,p,entry,hp,sy⟩ := (qval_mem_l O z gen vσ).mp mem
    have force := ((code.2.2.2 s p).mp entry).2.2
    exact (UnarySchema.denote_iff φ η y).mpr
      ((forcing_truth_l O z gen φ.code.erase φ.code.closed (ρ.push s) (η.push y)
        (env_val_push_l z vals sy)).mp ⟨p,hp,force⟩)
  · intro truth
    obtain ⟨t,ct,_,_⟩ := zf_check_l M z code.2.1 D
    obtain ⟨s,sw,sy⟩ := pool.represent_l z O code.2.1 ct gen (jc D t ct) sub
    obtain ⟨p,hp,force⟩ := (forcing_truth_l O z gen φ.code.erase φ.code.closed
      (ρ.push s) (η.push y) (env_val_push_l z vals sy)).mpr
        ((UnarySchema.denote_iff φ η y).mp truth)
    exact (qval_mem_l O z gen vσ).mpr ⟨s,p,
      (code.2.2.2 s p).mpr ⟨(pool s).mp sw,(gen.proper p hp).1,force⟩,hp,sy⟩

end
#print axioms issue30_bounded_term
#print axioms issue30_bounded_term_truth
end UltimateL.Intro.WeakCollapse
