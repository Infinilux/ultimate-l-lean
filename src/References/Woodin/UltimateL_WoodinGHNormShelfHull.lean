import UltimateL_WoodinGHNormShelfAlgebra
import UltimateL_WoodinGHLocalFiniteHull

/-! Finite-fragment hulls for a concrete shelf in the same true
successor. A tuple is paired only if its value is within a chosen
transitive enclosure. This suffices for a successful query because
its true witness rule already contains the whole tuple hereditarily. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1400000

private theorem tuple_mem {D H : M.Domain} (td : M.TransitiveSet D)
    (pair : ∀ t a b, M.mem t D → M.mem a H → M.mem b H → KPair_d M t a b → M.mem t H)
    {n : Nat} (v : Fin (n+1) → M.Domain) {t : M.Domain} (dt : M.mem t D)
    (inside : ∀ i,M.mem (v i) H) (tp : Rt_tuple_d v t) : M.mem t H := by
  induction n generalizing t with
  | zero => exact tp ▸ inside 0
  | succ n ih =>
    obtain ⟨b,p,rest⟩ := tp
    exact pair t (v 0) b dt (inside 0)
      (ih (fun i=>v i.succ) (p.mem_l M td dt).2 (fun i=>inside i.succ) rest) p

variable {w R f g e V U A T X F : M.Domain}

include Z in
theorem gh_norm_shelf_real_hull {d : M.Domain} {Φ : Lr_family}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ew : M.mem e w)
    (tv : M.TransitiveSet V) (rudV : Rd_closed_d V) (wv : M.MemberSubset w V)
    (step : Jh_step_d V U) (wu : M.mem w U) (ru : M.mem R U) (au : M.mem A U)
    (xu : M.mem X U) (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R X F)
    (rx : M.MemberSubset R X) (xa : M.MemberSubset X A) (dx : M.mem d X)
    (tu : M.mem T U) (shelf : GhNormQueryShelf Z ⟨⟨d,xa d dx⟩⟩ w e R T Φ) :
    ∃ H G, M.mem H U ∧ M.mem G U ∧ GhNormPartialNames (M:=M) R H G ∧
      M.MemberSubset X H ∧ ∃ (ha : M.MemberSubset H A) (dh : M.mem d H),
        GhHullQueries ha ⟨⟨d,dh⟩⟩ ⟨⟨d,xa d dx⟩⟩ Φ := by
  have rud := (jh_step_spec_l K₁ step).1
  have tr := jh_step_transitive_l K₁ tv step
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have eu := tr w wu e ew
  obtain ⟨D₀,du₀,td₀,ad₀⟩ := gh_norm_successor_enclosure Z tv step A au
  obtain ⟨D,du,td,up,store⟩ := rd_finite_enclosed_l K rud du₀ td₀ [T] (by
    intro x hx
    apply gh_norm_successor_enclosure Z tv step
    exact (List.mem_singleton.mp hx).symm ▸ tu)
  have ad := up A ad₀
  have tD := store T (by simp)
  obtain ⟨DD,keys,ops,pu,ku,ou,op⟩ := gh_norm_successor_shelf_ops Z tv step wu eu du tu
  obtain ⟨RD,bu,rp⟩ := gh_club_product Z rud ru du
  let P : GhNormTermData M := ⟨w,R,f,g,e,f,g,D,X,F,DD,keys,ops,RD⟩
  have ok : P.Correct Z := ⟨real,idx,ew,fr,gr,gh_index_distinct Z real.1 idx,fun y h=>td A ad y (xa y h),
    names,rp,fun _ _ _ _ _ hi ha hb hx hy ox oy=>op.single Z shelf hi ha hb hx hy ox oy⟩
  have fU := tr R ru f fr
  have gU := tr R ru g gr
  have stored : P.Stored U := by
    intro y hy
    simp only [P,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨H₀,G,h₀u,gu,cl⟩ := GhNormTermData.named_hull Z ok tv rudV wv step stored
  obtain ⟨Y,yu,ydef⟩ := rud.exists_l K .diff h₀u au h₀u
  obtain ⟨H,hu,hdef⟩ := rud.exists_l K .diff h₀u yu h₀u
  have cut y : M.mem y H ↔ M.mem y H₀ ∧ M.mem y A := by
    classical
    change M.mem y H ↔ _
    have c₁ : M.mem y Y ↔ M.mem y H₀ ∧ ¬M.mem y A := ydef y
    have c₂ : M.mem y H ↔ M.mem y H₀ ∧ ¬M.mem y Y := hdef y
    rw [c₂,c₁]
    exact ⟨fun h=>⟨h.1,Classical.byContradiction fun n=>h.2 ⟨h.1,n⟩⟩,fun h=>⟨h.1,fun n=>n.2 h.2⟩⟩
  have keep y (h : M.mem y X) := (cut y).mpr ⟨cl.keeps y h,xa y h⟩
  have ha : M.MemberSubset H A := fun y hy=>((cut y).mp hy).2
  refine ⟨H,G,hu,gu,⟨fun y yh=>cl.names.1 y ((cut y).mp yh).1,
    fun r rr a ah b bh ra rb=>cl.names.2 r rr a ((cut a).mp ah).1 b ((cut b).mp bh).1 ra rb⟩,
    keep,ha,keep d dx,?_⟩
  have pair p a b (pd : M.mem p D) (ah : M.mem a H₀) (bh : M.mem b H₀) (ab : KPair_d M p a b) :=
    cl.applies e a b p ew ah bh pd ((op.eval e a b p ew (cl.subset a ah) (cl.subset b bh) pd).mpr (.inl ⟨rfl,ab⟩))
  have da := xa d dx
  have dh := keep d dx
  intro q member ρ witness
  let η := image_env_l (ghHullInc ha ⟨⟨d,dh⟩⟩ ⟨⟨d,da⟩⟩) ρ
  let v : Fin (q.1+1) → {y // M.mem y A} := Fin.lastCases ⟨d,da⟩ η.bound
  have eq j : v j.castSucc = η.bound j := Fin.lastCases_castSucc ..
  have vlast : v (Fin.last q.1) = ⟨d,da⟩ := Fin.lastCases_last ..
  have vh : ∀ j, M.mem (v j).val H₀ := by
    apply Fin.lastCases
    · rw [vlast];exact (cut d).mp dh |>.1
    · intro j
      rw [eq j];exact ((cut _).mp (ρ.bound j).property).1
  obtain ⟨t,tp⟩ := rt_tuple_exists_l K (fun i=>(v i).val)
  obtain ⟨i,L,il,resp⟩ := shelf.answers q member
  obtain ⟨r,h,y,rr,pc,hy,qy⟩ := resp η v t eq tp witness
  have ld := (rd_entry_transitive_l td tD il).2
  have hD := (rd_entry_transitive_l td ld hy).1
  have tH := tuple_mem td pair (fun i=>(v i).val) (pc.mem_l M td hD).1 vh tp
  have rh := cl.keeps r (rx r rr)
  have yd := td A ad y.val y.property
  have iw := (shelf.label i L il).1
  have yh := cl.applies i t r y.val iw tH rh yd ((op.eval i t r y.val iw (cl.subset t tH)
    (cl.subset r rh) yd).mpr (.inr ⟨L,h,il,pc,hy⟩))
  exact ⟨⟨y.val,(cut _).mpr ⟨yh,y.property⟩⟩,qy⟩

#print axioms gh_norm_shelf_real_hull
end UltimateL.Intro.RankMarker
