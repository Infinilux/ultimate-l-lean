import UltimateL_WoodinIssue30LocalTable
/-!
# Steel 6.5: turns the old square's full trace into an actual function value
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
variable {F : Structure.{v}}

theorem pair_read (ext : Extensional M) (pair : KPair_d M d a b) :
    M.mem d x ↔ Rd_entry_d (M:=M) a b x :=
  ⟨fun h => ⟨d,pair,h⟩,fun ⟨_,p,m⟩ => kpair_unique_l M ext p pair ▸ m⟩

theorem real_subset (kM : M.Models KP) (K : N.Models KP) (e : FullMap N M)
    {w D : N.Domain} (sq : N.IsCartesianProduct J₀ D w w)
    (rx : Fn0_d (M:=M) (e.map w) (e.map w) x) : M.MemberSubset x (e.map D) :=
  fun z h => (image_product_l (hEN:=kM.1) (hPN:=KP.exists_pair kM)
    e.map e.inj e.full sq z).mpr (rx.1 z h)

theorem trace_real (kM : M.Models KP) (K : N.Models KP) (kF : F.Models KP)
    (e : FullMap N M) (j : FullMap N F) {w D : N.Domain}
    (sq : N.IsCartesianProduct J₀ D w w)
    (rx : Fn0_d (M:=M) (e.map w) (e.map w) x) (y : F.Domain) :
    (F.MemberSubset y (j.map D) ∧ ∀ d, F.mem (j.map d) y ↔ M.mem (e.map d) x) ↔
    Fn0_d (M:=F) (j.map w) (j.map w) y ∧ Fn_read_d e.map j.map y x := by
  have jf := image_product_l (hEN:=kF.1) (hPN:=KP.exists_pair kF) j.map j.inj j.full sq
  constructor
  · rintro ⟨sub,h⟩
    have edge a b : Rd_entry_d (M:=M) (e.map a) (e.map b) x ↔
        Rd_entry_d (M:=F) (j.map a) (j.map b) y := by
      obtain ⟨d,pair⟩ := J₀.total a b
      exact (pair_read kM.1 (image_kpair_l e.map e.full pair)).symm.trans
        ((h d).symm.trans (pair_read kF.1 (image_kpair_l j.map j.full pair)))
    have ry : Fn0_d (M:=F) (j.map w) (j.map w) y := by
      refine ⟨fun p hp => (jf p).mp (sub p hp),?_,?_⟩
      · intro a aw
        obtain ⟨i,iw,rfl⟩ := (j.full w a).mp aw
        obtain ⟨b,bw,ab⟩ := rx.2.1 (e.map i) (e.mem.mpr iw)
        obtain ⟨l,lw,rfl⟩ := (e.full w b).mp bw
        exact ⟨j.map l,j.mem.mpr lw,(edge i l).mp ab⟩
      · intro a aw b bw c cw ab ac
        obtain ⟨i,iw,rfl⟩ := (j.full w a).mp aw
        obtain ⟨d,dw,rfl⟩ := (j.full w b).mp bw
        obtain ⟨l,lw,rfl⟩ := (j.full w c).mp cw
        exact congrArg j.map (e.inj (rx.2.2 _ (e.mem.mpr iw) _ (e.mem.mpr dw) _ (e.mem.mpr lw)
          ((edge i d).mpr ab) ((edge i l).mpr ac)))
    refine ⟨ry,?_⟩
    intro a b
    constructor
    · intro ab
      obtain ⟨i,_,rfl⟩ := (e.full w a).mp (rx.bound_l ab).1
      obtain ⟨l,_,rfl⟩ := (e.full w b).mp (rx.bound_l ab).2
      exact ⟨i,l,rfl,rfl,(edge i l).mp ab⟩
    · rintro ⟨i,l,rfl,rfl,ab⟩
      exact (edge i l).mpr ab
  · rintro ⟨ry,law⟩
    have yD := real_subset kF K j sq ry
    have xD := real_subset kM K e sq rx
    refine ⟨yD,?_⟩
    intro d
    by_cases h : N.mem d D
    · obtain ⟨i,_,l,_,pair⟩ := (sq d).mp h
      exact (pair_read kF.1 (image_kpair_l j.map j.full pair)).trans
        ((law.entry_l e.inj i l).symm.trans (pair_read kM.1 (image_kpair_l e.map e.full pair)).symm)
    · exact iff_of_false (fun p => h (j.mem.mp (yD _ p))) (fun p => h (e.mem.mp (xD _ p)))

theorem Table.fn_value (kM : M.Models KP) (z : N.Models ZF)
    (e : FullMap N M) {Q S w D : N.Domain} {G : N.Domain → Prop}
    (sq : N.IsCartesianProduct (kp_pair_l (ZF.modelsKP z)) D w w)
    (O : Cond_order_d N Q S Q) (g : Generic_d N Q S Q G)
    (rx : Fn0_d (M:=M) (e.map w) (e.map w) x) :
    Table e D G x ↔ ∃ τ, Name_d N Q τ ∧ Fn_value_d z e.map Q S Q w τ G x := by
  have kN := ZF.modelsKP z
  have kF := ZF.modelsKP (preserves_zf_l O z g)
  rw [Table.subvalue z G e O g D x (real_subset kM kN e sq rx)]
  constructor
  · rintro ⟨j,y,ground,sub,read⟩
    obtain ⟨τ,n,v⟩ := value_name_l y
    obtain ⟨fy,h⟩ := (trace_real kM kN kF e j sq rx y).mp ⟨sub,read⟩
    exact ⟨τ,n,j.map,y,v,ground,fy,h⟩
  · rintro ⟨τ,_,j,y,_,ground,fy,h⟩
    obtain ⟨a,ha⟩ := g.inhabited
    obtain ⟨i,ck,full,inj⟩ := check_map_l O z g ha
    have eq : i = j := funext fun d => (gval_check_map_l O z g ha i ck d _).mp (ground d)
    subst i
    let m : FullMap N (extension_l N z Q S Q G) := ⟨j,inj,full⟩
    exact ⟨m,y,ground,(trace_real kM kN kF e m sq rx y).mpr ⟨fy,h⟩⟩

#print axioms Table.fn_value
#print axioms trace_real
end UltimateL.Intro.WeakCollapse.Steel66
