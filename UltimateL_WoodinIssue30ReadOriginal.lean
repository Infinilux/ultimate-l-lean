import UltimateL_WoodinIssue30CompareSigned
/-!
# One point of Steel's (★), with the actual prescribed full generic

No inclusion of the success set in a ground model and no nonemptiness
assumption on it. The signed transfer applies to the old set in the
given model D; it is not an agreement of two existence assertions.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric Window
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : M.Domain → T.Domain) (ground : ∀ z, Gval_d M B S B H z (j z))
  (U : T.Domain) (origR : ReadsStar C w Λ B S H U)
  (a : Packet M) (real : Fn0_d (M:=M) w w a.y)

include hw lim wl cof ψ L in
set_option maxHeartbeats 2200000 in
theorem packet_ground :
    ∃ pack, ∃ F : TwinGround M w Λ pack, ∃ q : Packet F.W,
      q.map F.π = a.map F.μ ∧ ∃ A P R, F.π P = F.μ B ∧ F.π R = F.μ S ∧
        Levy (ZFC.models_zf_l F.cw) F.n F.l A P R := by
  obtain ⟨pack,F,inside⟩ := aligned_ground C hw lim wl cof ψ
    [X₀,B,S,a.tree,a.p,a.x,a.f,a.g,a.β,a.y]
  obtain ⟨A,ao⟩ := inside X₀ (by simp)
  obtain ⟨P,po⟩ := inside B (by simp)
  obtain ⟨R,ro⟩ := inside S (by simp)
  obtain ⟨t,ht⟩ := inside a.tree (by simp)
  obtain ⟨p,hp⟩ := inside a.p (by simp)
  obtain ⟨x,hx⟩ := inside a.x (by simp)
  obtain ⟨f,hf⟩ := inside a.f (by simp)
  obtain ⟨g,hg⟩ := inside a.g (by simp)
  obtain ⟨b,hb⟩ := inside a.β (by simp)
  obtain ⟨y,hy⟩ := inside a.y (by simp)
  refine ⟨pack,F,⟨t,p,x,f,g,b,y⟩,?_,A,P,R,po,ro,
    pull_levy C F.cw F.cn F.diag F.ground F.omega F.height po ao ro L⟩
  simp only [Packet.map,ht,hp,hx,hf,hg,hb,hy]

include hw lim wl cof L orig ground origR real in
set_option maxHeartbeats 4200000 in
theorem read_original {D : Structure.{0}} (zd : D.Models ZF) (d : FullMap D T)
    (m : Env D 10) (old : Formula.satisfies m (fromLeft_m ψ))
    (sameRow : same ((a.map j).row (j w) U) (image_env_l d.map m)) :
    a.issued Z ψ ∧ (a.read Z ψ ↔ T.mem (j a.y) (d.map (m.bound 9))) := by
  classical
  obtain ⟨pack,F,q,align,A,P,R,po,ro,low⟩ := packet_ground C hw lim wl cof ψ L a
  have u := cofinal_of_woodins C cof
  obtain ⟨nw,ol,cl⟩ := F.facts C hw lim.1 u
  let zW := ZFC.models_zf_l F.cw
  let zN := ZFC.models_zf_l F.cn
  have rq : Fn0_d (M:=F.W) F.n F.n q.y := by
    apply (q.real_elem zW zN F.ground F.n).mpr
    rw [F.omega,align]
    exact (a.real_elem Z zN F.diag w).mp real
  obtain ⟨gen,e,V,base,read,id⟩ := F.realize nw ol cl low
  obtain ⟨i,under⟩ := Classical.axiomOfChoice (gval_exists_l zW gen)
  have ze := preserves_zf_l (Levy.poset zW low) zW gen
  obtain ⟨l,works⟩ := finite_comparison ψ
  let b := decide (T.mem (j a.y) (d.map (m.bound 9)))
  have bit : T.mem (j a.y) (d.map (m.bound 9)) ↔ b = true := decide_eq_true_iff.symm
  have left := ask_of_original zd ψ l b ((a.map j).row (j w) U) d m old sameRow bit
  have right := (F.transfer_packet ψ q C hw lim.1 u L orig po ro low a align
    j ground i under U V origR read l b).mp left
  obtain ⟨issued,out⟩ := F.compare_signed ψ q ze nw rq e i V
    (fun c => base c _ (under c)) id l works b right
  have one := (q.issued_elem ψ zW zN F.ground).mp issued
  have two := (q.read_elem ψ zW zN F.ground).symm.trans (out.trans bit.symm)
  rw [align] at one two
  exact ⟨(a.issued_elem ψ Z zN F.diag).mpr one,(a.read_elem ψ Z zN F.diag).trans two⟩

#print axioms packet_ground
#print axioms read_original
end UltimateL.Intro.WeakCollapse.Steel66
