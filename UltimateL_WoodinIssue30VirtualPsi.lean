import UltimateL_WoodinIssue30MatchedForce
/-!
# Issue 30: the same p forces virtual minimality

No new condition or name of a revised winning set enters the change
of reading. This is over arbitrary ZF, including externally
uncountable and ill-founded original readout models.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section
variable (τ : UnarySchema 3) (addr : UnarySchema 2)
local_alias "σ" => issue30PointedSchema τ
local_alias "old" => issue30PositionSchema issue30MarkSchema addr
local_alias "newCode" => issue30PositionSchema issue30VirtualSchema addr

theorem issue30_virtual_psi_countable
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    {w L p S x f g ξ B : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (safe : Issue30Fence (M:=M) w S L)
    (given : Issue30Psi Z σ old p S x f g ξ B) :
    Issue30Psi Z σ newCode p S x f g ξ B := by
  obtain ⟨P,V,u,R,U,order,hp,real,power,ox,force⟩ := given
  refine ⟨P,V,u,R,U,order,hp,real,power,ox,?_⟩
  apply issue30_force_win_from_hits Z _ order.1 hp
  intro q hq qp
  obtain ⟨e,onto⟩ := count
  obtain ⟨G,gen,gq⟩ := internal_generic_l order.1 e onto hq
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hq))
  have gp := gen.upward q p gq hp qp
  let E := extension_l M Z P V P G
  have ZE := preserves_zf_l order.1 Z gen
  obtain ⟨k,ck,kf,ki⟩ := check_map_l order.1 Z gen gp
  have kg d := (gval_check_map_l order.1 Z gen gp k ck d (k d)).mpr rfl
  obtain ⟨H,read,_⟩ := Generic_d.value_set_l Z order.1 gen k kg
  obtain ⟨h,path,only⟩ := issue30_generic_path Z hw space order gen k kg H read
  have kw := image_omega_kp_l k ki kf Z (ZF.modelsKP ZE) hw
  have ks := image_fseq_l Z ZE k ki kf hw kw space
  have sf := issue30_fence_image Z ZE (⟨k,ki,kf⟩ : FullMap M E) safe
  have win := issue30_forced_win Z old order.1 gen gp k kg read force
  exact ⟨G,gen,gq,k,H,kg,read,issue30_virtual_win ZE addr kw ks path only sf win⟩

set_predicate Issue30TransferSource / issue30TransferSource_m (a:7) bound in M
    using Z, I, Z.1, (ZF.modelsKP Z) :=
  ⟪Issue30Psi[σ,old] (a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] ) ∧
    ∃ w L, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
      Issue30Fence(w,a[1] ,L)⟫

set_predicate Issue30TransferTarget / issue30TransferTarget_m (a:7) bound in M
    using Z, (ZF.modelsKP Z), Z.1 :=
  ⟪Issue30Psi[σ,newCode] (a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] )⟫

theorem issue30_virtual_psi {w L p S x f g ξ B : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (safe : Issue30Fence (M:=M) w S L)
    (given : Issue30Psi Z σ old p S x f g ξ B) :
    Issue30Psi Z σ newCode p S x f g ξ B := by
  let a : Env M 7 := ⟨fun i => [p,S,x,f,g,ξ,B].get i,fun _ => p⟩
  have start := (issue30TransferSource_sat_l Z τ addr a).mpr ⟨given,w,L,hw,space,safe⟩
  change Issue30TransferTarget Z τ addr a.bound
  apply (issue30TransferTarget_sat_l Z τ addr a).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ:=ZF)
    (issue30TransferSource_m τ addr) (issue30TransferTarget_m τ addr)
    (issue30TransferSource_m_freeClosed _ _) (issue30TransferTarget_m_freeClosed _ _) _ Z a start
  intro N ZN e onto r prem
  obtain ⟨ok,u,T,hu,fs,sf⟩ := (issue30TransferSource_sat_l ZN τ addr r).mp prem
  exact (issue30TransferTarget_sat_l ZN τ addr r).mpr
    (issue30_virtual_psi_countable ZN τ addr ⟨e,onto⟩ hu fs sf ok)

end

open Relative
variable (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ

noncomputable def issue30VirtualReadSchema : UnarySchema 5 :=
  issue30ReadSchema σ (issue30PositionSchema issue30VirtualSchema addr)

theorem issue30_dual_read {w L P V p S R D x f g : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w L)
    (sub : M.MemberSubset D R) (yes : GhFixedGoal (M:=M) x f g D R)
    (order : Issue30Order σ P V) (hp : M.mem p P)
    (dense : Issue30Dense Z ψ w L R P) (dc : Dc_d I w)
    (tree : Issue30GoodTree Z w S)
    (can : Issue30CanSee (issue30BareSchema ψ) P V p S R D) :
    ∃ q ξ B, M.mem q P ∧ Entry_d M q p V ∧
      Issue30Psi Z σ (issue30PositionSchema issue30MarkSchema addr) q S x f g ξ B ∧
      Issue30Psi Z σ (issue30PositionSchema issue30VirtualSchema addr) q S x f g ξ B ∧
      M.MemberSubset B R ∧ GhFixedGoal (M:=M) x f g B R ∧
      Issue30Exact (issue30LiteralRead ψ) (issue30Args q S x f g) w B ∧
      Issue30Exact (issue30VirtualReadSchema ψ) (issue30Args q S x f g) w B := by
  obtain ⟨q,ξ,B,hq,qp,given,small,pass,exactB⟩ :=
    issue30_ground_choice Z ψ real space sub yes order hp dense dc tree can
  have same := issue30_virtual_psi Z τ addr real.1 space
    (issue30_ground_fence Z real.1 space dc tree) given
  exact ⟨q,ξ,B,hq,qp,given,same,small,pass,exactB,(issue30_fixed_read Z σ _ real same).1⟩

#print axioms issue30_virtual_psi
#print axioms issue30_dual_read
end UltimateL.Intro.WeakCollapse
