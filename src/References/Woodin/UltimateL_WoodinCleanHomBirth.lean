import UltimateL_WoodinHomStarOldAlphabet
import UltimateL_WoodinSeedPosetAlignment

/-! Normalize the birth forcing of an arbitrary derived pointset. The
source convention does not require the order object itself to be a
subset of P×P. It is replaced inside Vδ, without changing either
full signed section or the bounded forcing assertion. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "O" => Levy.poset Z hi
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ x, Gval_d M P U P G x (e.map x))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include hi g in
private theorem transport_checked_subset (s t : Stage) (f : FullMap s.model t.model)
    (fix : ∀ x, f.map (s.j.map x) = t.j.map x) {B : M.Domain}
    {T : s.model.Domain} (tr : s.model.MemberSubset T (s.j.map B)) : t.i.map (f.map T) = s.i.map T := by
  apply ZE.1.eq_of_same_members
  intro y
  have eq z (hz : s.model.mem z T) : t.i.map (f.map z) = s.i.map z := by
    obtain ⟨a,_,rfl⟩ := (s.j.full B z).mp (tr z hz)
    exact (congrArg t.i.map (fix a)).trans ((t.square a).trans (s.square a).symm)
  exact ((f.composed t.i).full T y).trans ((exists_congr fun z => and_congr_right fun hz => by
    change t.i.map (f.map z) = y ↔ _; rw [eq z hz]).trans (s.i.full T y).symm)

/-- All names, not just checked objects, are read by the chosen inclusion. -/
def ReadsAllNames (s : Stage) : Prop :=
  ∀ x τ, Qval_d M s.P₀ s.R₀ s.P₀ (fun p => M.mem p s.P₀ ∧ G p) τ x →
    Qval_d M P U P G τ (s.i.map x)

include hi g eg in
private theorem clean_named_stage (s : Stage)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {V : M.Domain} (rank : V_d I δ V) :
    ∃ t : Stage, t.α = s.α ∧ M.mem t.P₀ V ∧ M.mem t.R₀ V ∧ ReadsAllNames C e t ∧
      ∃ k : FullMap s.model t.model, (∀ z, k.map (s.j.map z) = t.j.map z) ∧ Elementary s.model t.model k.map := by
  obtain ⟨VQ,cp⟩ := ZF.exists_cartesianProduct Z I s.K₀ s.α
  obtain ⟨W,pow⟩ := ZF.exists_powerSet Z VQ
  have pV : M.mem s.P₀ V := by
    have aV := ZF.v_ordinal_mem_l I Z rank s.lt
    have kV := ZF.v_product_mem_l I Z rank reg.isLimitOrdinal aV (ZF.v_ordinal_mem_l I Z rank wd) s.low.positions
    apply v_subset_mem_l I rank (v_power_mem_l I rank reg.isLimitOrdinal
      (ZF.v_product_mem_l I Z rank reg.isLimitOrdinal kV aV cp) pow)
    intro p hp
    apply (pow p).mpr
    intro z hz
    have fn := ((s.low.conditions p).mp hp).1
    obtain ⟨a,b,en⟩ := fn.1.1.1 z hz
    have ab := fn.1.2 a b ⟨z,en,hz⟩
    exact (cp z).mpr ⟨a,ab.1,b,ab.2,en⟩
  obtain ⟨U₀,uv,lo,h,rename⟩ := clean_levy_order_in_rank (C:=C) rank reg.isLimitOrdinal s.low pV s.gen
  let O₀ := Levy.poset Z lo
  obtain ⟨p,hp⟩ := h.inhabited
  obtain ⟨a,ac,af,ai⟩ := check_map_l O₀ Z h hp
  let N := extension_l M Z s.P₀ U₀ s.P₀ (fun p => M.mem p s.P₀ ∧ G p)
  let j : FullMap M N := ⟨a,ai,af⟩
  have ag z := (gval_check_map_l O₀ Z h hp a ac z (a z)).mpr rfl
  obtain ⟨i,fix,names⟩ := literal_prefix C lo hi g e eg h j ag hw (sl.1.1.mem s.lt)
    (sl.1.1.transitive.memberSubset s.lt) (fun _ => Iff.rfl)
  let t : Stage := ⟨s.α,s.lt,s.K₀,s.P₀,U₀,lo,h,j,i,ag,fix⟩
  obtain ⟨u,um,ui,uo,over⟩ := rename
  have uf (x : s.model.Domain) (y : t.model.Domain) :
      t.model.mem y (u x) ↔ ∃ z, s.model.mem z x ∧ u z = y := by
    constructor
    · intro hy
      obtain ⟨b,eq⟩ := uo y
      exact ⟨b,(um b x).mpr (eq.symm ▸ hy),eq⟩
    · rintro ⟨b,hb,eq⟩
      exact eq ▸ (um b x).mp hb
  let k : FullMap s.model t.model := ⟨u,ui,uf⟩
  have sq z : k.map (s.j.map z) = t.j.map z := ((over _ _).mp (s.ground z)).unique_l O₀ Z h (ag z)
  have elem : Elementary s.model t.model k.map := by
    intro n φ fc ρ η bd
    exact (Formula.closed_env_l φ fc (funext bd)).trans (formula_image_l k.map uo um φ ρ).symm
  exact ⟨t,rfl,pV,uv,names,k,sq,elem⟩

include hi g eg in
/-- The cofinal bounded capture of an *arbitrary* full real can always
be chosen with both literal forcing sets in Vδ and a genuinely
name-preserving inclusion in the full collapse. -/
theorem clean_real_after_stage (s : Stage)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {V : M.Domain} (rank : V_d I δ V) {x : E.Domain} (fx : Fn0_d (e.map w) (e.map w) x) :
    ∃ t : Stage, M.MemberSubset s.α t.α ∧ M.mem t.P₀ V ∧ M.mem t.R₀ V ∧ ReadsAllNames C e t ∧
      ∃ y, Fn0_d (t.j.map w) (t.j.map w) y ∧ t.i.map y = x := by
  obtain ⟨u,le,y,fy,eq⟩ := real_after_stage hi g eg s hw wd reg sl fx
  obtain ⟨t,height,pv,rv,names,k,sq,_⟩ := clean_named_stage C hi g e eg u hw wd reg sl rank
  obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I w w
  let W := ZFC.models_zf_l u.zfc
  have box := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) u.j.map u.j.inj u.j.full prod
  have sub : u.model.MemberSubset y (u.j.map B) := fun z hz => (box z).mpr (fy.1 z hz)
  have mv := transport_checked_subset C hi g e u t k sq sub
  exact ⟨t,height ▸ le,pv,rv,names,k.map y,
    sq w ▸ image_fn0_weak_l (ZF.modelsKP W) (ZFC.models_zf_l t.zfc).1 k.map k.inj k.full fy,mv.trans eq⟩

include hi g eg in
theorem clean_birth_of_hom_star
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {V : M.Domain} (rank : V_d I δ V) {A : E.Domain}
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) :
    ∃ Ω Q F, M.IsOrdinal Ω ∧ M.IsCartesianProduct I Q w Ω ∧ Fseq_space_d I w Q F ∧
      ∃ t : Stage, M.mem t.P₀ V ∧ M.mem t.R₀ V ∧ ReadsAllNames C e t ∧ ∃ TP TN R₀ X : t.model.Domain,
        GroundPair (ZFC.models_zf_l t.zfc) (t.j.map w) R₀ X (t.j.map Ω) (t.j.map Q) (t.j.map F) TP TN ∧
        WilsonCoverBelow (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map δ) (t.j.map w)
          (t.j.map Q) (t.j.map F) TP TN ∧
        ∀ x, Fn0_d (e.map w) (e.map w) x →
          (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (t.i.map TP) x ↔ E.mem x A) ∧
          (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (t.i.map TN) x ↔ ¬ E.mem x A) := by
  obtain ⟨Ω,Q,F,oo,q,f,s,T,S,R,X,_,gp,bc,signs⟩ := old_alphabet_of_hom_star C hi g e eg hw wd reg sl hom
  obtain ⟨t,_,pV,uv,live,k,sq,elem⟩ := clean_named_stage C hi g e eg s hw wd reg sl rank
  have trees := gp.2.2.2
  have tp : Tree_d (t.j.map F) (k.map T) := sq F ▸ image_tree_l k.map k.inj k.full trees.1
  have tn : Tree_d (t.j.map F) (k.map S) := sq F ▸ image_tree_l k.map k.inj k.full trees.2.1
  have et := transport_checked_subset C hi g e s t k sq trees.1.1
  have es := transport_checked_subset C hi g e s t k sq trees.2.1.1
  let ZN := ZFC.models_zf_l t.zfc
  have hw' := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP ZN) hw
  have q' := image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN)) t.j.map t.j.inj t.j.full q
  have words := image_fseq_l Z ZN t.j.map t.j.inj t.j.full hw hw' f
  obtain ⟨R',X',ground,_⟩ := ground_trace_of_signed_images t.zfc ZE t.i hw' q' words tp tn
    (by simpa only [t.square,et,es] using signs)
  have wb := wilson_cover_below_elementary (ZFC.models_zf_l s.zfc) ZN elem bc
  exact ⟨Ω,Q,F,oo,q,f,t,pV,uv,live,k.map T,k.map S,R',X',ground,(by simpa only [sq] using wb),
    (by simpa only [et,es] using signs)⟩

#print axioms clean_real_after_stage
#print axioms clean_birth_of_hom_star
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
