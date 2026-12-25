import UltimateL_WoodinIssue30FactorClash
/-!
# No ground tree of opposite sign projects a real of the original window

The point is bound in the transferred sentence. The same real and
the same factor are used on the two sides of the contradiction.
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
  (a : Packet M)
open SmallStep
local_alias "zT" => preserves_zf_l (Levy.poset Z L) Z orig
variable {R₀ A₀ B₀ Y₀ D₀ T₀ S₀ : M.Domain}
  (pair : GroundPair Z w R₀ A₀ B₀ Y₀ D₀ T₀ S₀)
  (ex : Issue30Exact (issue30VirtualReadSchema ψ) (args5 a) w A₀)
  (l : List Request)
  (works : ∀ D : Diagram, Admits D l → Input ψ D → FiniteShell.Output ψ D)

include hw lim wl cof L orig ground origR pair ex works in
set_option maxHeartbeats 3900000 in
theorem no_clash (bit : Bool) :
    ¬ Clash zT ψ l bit (a.map j) (j w) U (j Y₀) (j D₀) (j (side bit T₀ S₀)) := by
  intro bad
  obtain ⟨pack,F,inside⟩ := aligned_ground C hw lim wl cof ψ
    [X₀,B,S,a.tree,a.p,a.x,a.f,a.g,a.β,a.y,R₀,A₀,B₀,Y₀,D₀,T₀,S₀]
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
  obtain ⟨R',er⟩ := inside R₀ (by simp)
  obtain ⟨A',ea⟩ := inside A₀ (by simp)
  obtain ⟨B',eb⟩ := inside B₀ (by simp)
  obtain ⟨Y',ey⟩ := inside Y₀ (by simp)
  obtain ⟨D',ed⟩ := inside D₀ (by simp)
  obtain ⟨T',et⟩ := inside T₀ (by simp)
  obtain ⟨S',es⟩ := inside S₀ (by simp)
  let q : Packet F.W := ⟨t,p,x,f,g,b,y⟩
  have align : q.map F.π = a.map F.μ := by
    simp only [q,Packet.map,ht,hp,hx,hf,hg,hb,hy]
  obtain ⟨newPair,present⟩ := F.pull_pair ψ q C a align er ea eb ey ed et es pair ex
  have cl := cofinal_of_woodins C cof
  obtain ⟨nw,ol,cl'⟩ := F.facts C hw lim.1 cl
  have low := pull_levy C F.cw F.cn F.diag F.ground F.omega F.height po ao ro L
  obtain ⟨gen,d,V,base,read,eq⟩ := F.realize nw ol cl' low
  let zW := ZFC.models_zf_l F.cw
  obtain ⟨i,ci⟩ := check_embedding zW (Levy.poset zW low) gen
  have treeEq : F.π (side bit T' S') = F.μ (side bit T₀ S₀) := by
    rw [map_side F.π,map_side F.μ,et,es]
  have clash := (F.transfer_clash ψ q C hw lim.1 cl L orig po ro low a align
    j ground i.map ci U V origR read Y₀ D₀ _ Y' D' _ ey ed treeEq l bit).mp bad
  exact F.factor_clash ψ q (preserves_zf_l (Levy.poset zW low) zW gen) nw d i V
    (fun a => base _ _ (ci a)) eq l works newPair present bit clash

#print axioms no_clash
end UltimateL.Intro.WeakCollapse.Steel66
