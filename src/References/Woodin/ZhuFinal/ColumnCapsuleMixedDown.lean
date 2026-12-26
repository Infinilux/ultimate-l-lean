import ColumnCapsuleOrdinalQueryDown
import YesMetaZFC.SetTheory.Descriptive.Tree.HistoryTree
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateBoundedTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

private theorem avoid_branch {F B T f : N.Domain}
    (spec : ∀s,N.mem s T↔N.mem s F∧Af_avoid_d B s)
    (bs : N.MemberSubset B F) : Branch_d F T f↔Af_avoid_d B f := by
  constructor
  · intro branch b bb bf
    exact ((spec b).mp (branch b (bs b bb) bf)).2 b bb (fun _ h=>h)
  · intro avoid s sf sub
    exact (spec s).mpr ⟨sf,fun b bb bsub=>avoid b bb (fun p hp=>sub p (bsub p hp))⟩

include Z in
/-- Reflect a checked numerical FO diagram with an independent
ordinal rank column. The two rule families use exactly the same
first-column certificate; no replacement of a witness by another
accepted numerical relation. -/
theorem fixed_mixed_ordinal_query_down {w A h : N.Domain}
    (hw : N.IsOmega w) (dc : Dc_d I w) (proj : N.IsSetFunctionFromTo I h A w)
    (number rank : List (Af_rule N))
    {f g : M.Domain} (gf : Fn0_d (e.map w) (e.map A) g)
    (rec : Fseq_recode_d J (e.map h) g f)
    (num : ∀ r∈number.map (Af_rule.image_m e.map),¬r.reject_d f)
    (ord : ∀ r∈rank.map (Af_rule.image_m e.map),¬r.reject_d g) :
    ∃f g,Fn0_d w w f∧Fn0_d w A g∧Fseq_recode_d I h g f∧
      (∀r∈number,¬r.reject_d f)∧(∀r∈rank,¬r.reject_d g) := by
  let sep : Sep0_schema_d N := Sep_schema_d.bounded_l (ZF.separates_l W)
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I W hw w
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l I W hw A
  have ff (s : N.Domain) : N.mem s F↔∃n,N.mem n w∧Fn0_d n w s :=
    (fs s).trans ⟨fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_of_function_l K fn⟩,fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_function_l K fn⟩⟩
  have gg (s : N.Domain) : N.mem s G↔∃n,N.mem n w∧Fn0_d n A s :=
    (gs s).trans ⟨fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_of_function_l K fn⟩,fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_function_l K fn⟩⟩
  obtain ⟨B,b,br⟩ := af_vp_rules_forbidden_exact_l W.1 sep hw (hw.isOrdinal K) ff number
  obtain ⟨C,c,cr⟩ := af_vp_rules_forbidden_exact_l W.1 sep hw (hw.isOrdinal K) gg rank
  obtain ⟨P,ps⟩ := KP.kprod_exists_l K F F
  obtain ⟨Q,qs⟩ := KP.kprod_exists_l K G G
  obtain ⟨T,T',tr,t,te⟩ := af_tree_exists_l W.1 sep (ω:=w) (X:=w) (B:=B) ps
  obtain ⟨U,U',ur,u,ue⟩ := af_tree_exists_l W.1 sep (ω:=w) (X:=A) (B:=C) qs
  obtain ⟨V,v⟩ := tr_pull_exists_l I W h G T
  obtain ⟨Y,yr⟩ := tree_inter_exists_l W V U
  have yt := tree_inter_l (v.tree_l I W proj gs fs t) u yr
  have ow := image_omega_kp_l e.map e.inj e.full W K' hw
  have fp := image_fseq_l W Z e.map e.inj e.full hw ow fs
  have gp := image_fseq_l W Z e.map e.inj e.full hw ow gs
  have fpp s : M.mem s (e.map F)↔∃n,M.mem n (e.map w)∧Fn0_d n (e.map w) s :=
    (fp s).trans ⟨fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_of_function_l K' fn⟩,fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_function_l K' fn⟩⟩
  have gpp s : M.mem s (e.map G)↔∃n,M.mem n (e.map w)∧Fn0_d n (e.map A) s :=
    (gp s).trans ⟨fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_of_function_l K' fn⟩,fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_function_l K' fn⟩⟩
  have pq := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full proj
  have ffn := rec.function_l J Z pq (fn0_function_l K' gf)
  let sep' : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
  have b' := af_forbidden_spec_image_l W.1 Z.1 e.map e.inj e.full b
  have c' := af_forbidden_spec_image_l W.1 Z.1 e.map e.inj e.full c
  have ta := (af_tree_image_l W.1 Z.1 I.total e.map e.inj e.full tr te).1
  have ua := (af_tree_image_l W.1 Z.1 I.total e.map e.inj e.full ur ue).1
  have avf := (af_vp_rules_avoid_l Z.1 sep' ow (ow.isOrdinal K') fpp b' (fn0_of_function_l K' ffn)).mpr num
  have avg := (af_vp_rules_avoid_l Z.1 sep' ow (ow.isOrdinal K') gpp c' gf).mpr ord
  have bt : Branch_d (e.map F) (e.map T) f := by
    intro s sf sub
    exact (ta s).mpr ⟨sf,fun j jb jsub=>avf j jb (fun p hp=>sub p (jsub p hp))⟩
  have bu : Branch_d (e.map G) (e.map U) g := by
    intro s sf sub
    exact (ua s).mpr ⟨sf,fun j jb jsub=>avg j jb (fun p hp=>sub p (jsub p hp))⟩
  have vv := image_tree_pullback_l W Z e.map e.inj e.full proj gs v
  have bv := (vv.branch_l J Z ow pq gp fp (fn0_function_l K' gf) rec).mpr bt
  have yy s : M.mem s (e.map Y)↔M.mem s (e.map V)∧M.mem s (e.map U) := by
    constructor
    · intro sy
      obtain ⟨z,zy,rfl⟩ := (e.full Y s).mp sy
      exact ⟨e.mem.mpr ((yr z).mp zy).1,e.mem.mpr ((yr z).mp zy).2⟩
    · rintro ⟨sv,su⟩
      obtain ⟨z,zv,rfl⟩ := (e.full V s).mp sv
      exact e.mem.mpr ((yr z).mpr ⟨zv,e.mem.mp su⟩)
  have by' : Branch_d (e.map G) (e.map Y) g := fun s sf sub=>(yy s).mpr ⟨bv s sf sub,bu s sf sub⟩
  obtain ⟨g₀,gfn,gb⟩ := fixed_tree_branch_down W Z e hw dc gs yt (fn0_function_l K' gf) by'
  obtain ⟨f₀,ffn₀,rec₀⟩ := ZF.fseq_compose_l I W proj gfn
  have gbv : Branch_d G V g₀ := fun s sf sub=>((yr s).mp (gb s sf sub)).1
  have gbu : Branch_d G U g₀ := fun s sf sub=>((yr s).mp (gb s sf sub)).2
  have fbt := (v.branch_l I W hw proj gs fs gfn rec₀).mp gbv
  have av₀ := (avoid_branch tr (fun s sb=>((b s).mp sb).1)).mp fbt
  have ag₀ := (avoid_branch ur (fun s sb=>((c s).mp sb).1)).mp gbu
  exact ⟨f₀,g₀,fn0_of_function_l K ffn₀,fn0_of_function_l K gfn,rec₀,
    (br f₀ (fn0_of_function_l K ffn₀)).mp av₀,(cr g₀ (fn0_of_function_l K gfn)).mp ag₀⟩

#print axioms fixed_mixed_ordinal_query_down
end UltimateL.RouteCol

