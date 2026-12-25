import UltimateL_WoodinIssue30ReadTable
/-!
# Steel 6.5: genuine preservation of all old bounded tables

The restriction is over both old indices and the entire same forcing.
Conversely no new restriction on the acceptance table is introduced.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
variable {L₀ : Structure.{v}} {i : FullMap N M} {e : FullMap L₀ M} {f : FullMap N L₀}

theorem Rich.rectangle (z : N.Models ZFC) (kL : L₀.Models KP)
    (rich : Rich f) (A Q : N.Domain) (F : L₀.Domain) :
    ∃ S, ∀ a, N.mem a A → ∀ c, N.mem c Q →
      (Rd_entry_d (M:=N) a c S ↔ Rd_entry_d (M:=L₀) (f.map a) (f.map c) F) := by
  have K := ZF.modelsKP (ZFC.models_zf_l z)
  obtainₛ P, prod := ⟪A × Q⟫ using (kp_pair_l K)
  have big := image_product_l (hEN:=kL.1) (hPN:=KP.exists_pair kL) f.map f.inj f.full prod
  obtain ⟨T,mem⟩ := KP.intersection_exists_d kL (f.map P) F
  obtain ⟨S,rfl⟩ := rich P T (fun x h => ((mem x).mp h).1)
  refine ⟨S,?_⟩
  intro a ha c hc
  apply (link_entry K kL.1 f a c S).trans
  constructor
  · rintro ⟨p,h,ps⟩
    exact ⟨p,h,((mem p).mp ps).2⟩
  · rintro ⟨p,h,pf⟩
    exact ⟨p,h,(mem p).mpr ⟨(big p).mpr ⟨f.map a,f.mem.mpr ha,f.map c,f.mem.mpr hc,h⟩,pf⟩⟩

theorem Table.restrict (z : N.Models ZFC) (kL : L₀.Models KP) (rich : Rich f)
    (eq : ∀ d, e.map (f.map d) = i.map d) {G : L₀.Domain → Prop}
    (A Q : N.Domain) (proper : ∀ c, G c → L₀.mem c (f.map Q)) (x : M.Domain) :
    Table e (f.map A) G x ↔ Table i A (fun c => G (f.map c)) x := by
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨S,read⟩ := rich.rectangle z kL A Q F
    refine ⟨S,?_⟩
    intro d hd
    rw [← eq d,h _ (f.mem.mpr hd)]
    constructor
    · rintro ⟨c,hc,dc⟩
      obtain ⟨r,rq,rfl⟩ := (f.full Q c).mp (proper c hc)
      exact ⟨r,hc,(read d hd r rq).mpr dc⟩
    · rintro ⟨r,hr,dr⟩
      exact ⟨f.map r,hr,(read d hd r (f.mem.mp (proper _ hr))).mp dr⟩
  · rintro ⟨S,h⟩
    refine ⟨f.map S,?_⟩
    intro b hb
    obtain ⟨d,hd,rfl⟩ := (f.full A b).mp hb
    rw [eq d,h d hd]
    have ee := link_entry (ZF.modelsKP (ZFC.models_zf_l z)) kL.1 f
    constructor
    · rintro ⟨r,hr,dr⟩
      exact ⟨f.map r,hr,(ee d r S).mp dr⟩
    · rintro ⟨c,hc,dc⟩
      obtain ⟨r,_,rfl⟩ := (f.full Q c).mp (proper c hc)
      exact ⟨r,hc,(ee d r S).mpr dc⟩


section
variable (z : N.Models ZF) {Q S : N.Domain} (G : N.Domain → Prop)
local_alias "F₀" => extension_l N z Q S Q G

def Subvalue (i : FullMap N M) (Q S : N.Domain) (A : N.Domain) (x : M.Domain) : Prop :=
  let F := extension_l N z Q S Q G
  ∃ (j : FullMap N F) (y : F.Domain),
    (∀ d, Gval_d N Q S Q G d (j.map d)) ∧ F.MemberSubset y (j.map A) ∧
    ∀ d, F.mem (j.map d) y ↔ M.mem (i.map d) x

theorem Table.subvalue (i : FullMap N M) (O : Cond_order_d N Q S Q)
    (g : Generic_d N Q S Q G) (A : N.Domain) (x : M.Domain)
    (sub : M.MemberSubset x (i.map A)) :
    Table i A G x ↔ Subvalue z G i Q S A x := by
  obtainₛ P, prod := ⟪A × Q⟫ using (kp_pair_l (ZF.modelsKP z))
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨a,ha⟩ := g.inhabited
    obtain ⟨j,c,full,inj⟩ := check_map_l O z g ha
    have ground d : Gval_d N Q S Q G d (j d) :=
      (gval_check_map_l O z g ha j c d (j d)).mpr rfl
    obtain ⟨y,ys,read⟩ := (ct_subset_tables_l z prod (fun _ h => h) O g j ground).2 F
    refine ⟨⟨j,inj,full⟩,y,ground,ys,?_⟩
    intro d
    exact (read d).trans ⟨fun h' => (h d h'.1).mpr h'.2,fun h' =>
      ⟨i.mem.mp (sub _ h'),(h d (i.mem.mp (sub _ h'))).mp h'⟩⟩
  · rintro ⟨j,y,ground,ys,read⟩
    obtain ⟨F,_,law⟩ := (ct_subset_tables_l z prod (fun _ h => h) O g j.map ground).1 y ys
    exact ⟨F,fun d hd => (read d).symm.trans
      ((law d).trans ⟨And.right,fun h => ⟨hd,h⟩⟩)⟩
end

#print axioms Table.subvalue
#print axioms Table.restrict
end UltimateL.Intro.WeakCollapse.Steel66
